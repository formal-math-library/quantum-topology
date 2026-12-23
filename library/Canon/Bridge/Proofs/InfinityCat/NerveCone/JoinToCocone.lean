import Canon.Bridge.Proofs.InfinityCat.NerveCone.CylinderBridge
import Canon.Bridge.Proofs.InfinityCat.NerveCone.JoinPieces
import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Colimit

/-!
# Colimit cones over a point give colimit cocones

A map on the nerve of `K ⋆ [n]` gives a simplex of the slim slice under its restriction to `K`,
and a boundary of such simplices gives a map on the rim.  So the vertex of a colimit cone over a
point is strongly initial in the slim slice, and its cocone is a colimit cocone.  Together with
the converse this identifies the two notions (Lurie, *Higher topos theory*, Proposition 4.2.1.2).

## Main results

* `InfinityCat.NerveCone.isColimitCocone_of_isColimitOver`
* `InfinityCat.NerveCone.isColimitOver_iff_isColimitCocone`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open Canon.RelativeJoin InfinityCat.slimSlice

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{v} K] {n : ℕ} {C : SSet.{max u v}}

/-- The simplices of a map on `K ⋆ [n]` over the chains of `K`. -/
def joinFamily (G : nerve (Join K (Fin (n + 1))) ⟶ C) : nerve K ⟶ joinShift n C where
  app a := ↾fun κ ↦ G.app (op (joinObj n a.unop)) (joinChain κ)
  naturality _ b f := ConcreteCategory.hom_ext _ _ fun κ ↦
    (congrArg (G.app (op (joinObj n b.unop))) (joinMap_joinChain f.unop κ).symm).trans
      (NatTrans.naturality_apply G (joinMap n f.unop).op (joinChain κ))

/-- A map on `K ⋆ [n]` as a simplex of the slim slice under its restriction to `K`. -/
def slimOfJoin {p : nerve K ⟶ C} (G : nerve (Join K (Fin (n + 1))) ⟶ C)
    (hG : nerveMap (Join.inclLeft K (Fin (n + 1))) ≫ G = p) : (slimSlice p) _⦋n⦌ :=
  ⟨(joinFamily G, G.app (op ⦋n⦌) (Join.inclRight K (Fin (n + 1)) : ComposableArrows _ n)),
    fun a κ ↦ ⟨(NatTrans.naturality_apply G (leftIncl n a.unop).op (joinChain κ)).symm.trans
      ((congrArg (G.app _) (leftIncl_joinChain κ)).trans
        (congrArg (fun φ : nerve K ⟶ C ↦ φ.app a κ) hG)),
      (NatTrans.naturality_apply G (rightIncl n a.unop).op (joinChain κ)).symm.trans
        (congrArg (G.app _) (rightIncl_joinChain κ))⟩⟩

/-- The folded prism as the chains of pieces. -/
theorem fat_app_eq_chainOf {b : SimplexCategory} (σ : (nerve K).obj (op b)) (s : b ⟶ ⦋n⦌)
    (t : b ⟶ ⦋1⦌) :
    (fat K n).app (op b) ((σ, stdSimplex.objEquiv.symm s), stdSimplex.objEquiv.symm t) =
      chainOf σ (Canon.RelativeJoin.collapse s t) := by
  let P : ComposableArrows ((K × Fin (n + 1)) × Fin 2) b.len :=
    (σ.prod' (SimplexCategory.toCat.map s).toFunctor).prod' (SimplexCategory.toCat.map t).toFunctor
  change (P ⋙ Cyl.topIncl ⋙ Cyl.foldFirst (K := K) (r := n) : ComposableArrows _ b.len) = _
  have hobj : ∀ i, (P ⋙ Cyl.topIncl ⋙ Cyl.foldFirst (K := K) (r := n)).obj i =
      (chainOf σ (Canon.RelativeJoin.collapse s t)).obj i := fun i ↦ by
    change Cyl.foldFirst.obj (Cyl.topObj ((σ.obj i, s.toOrderHom i), t.toOrderHom i)) =
      (joinChain σ).obj (if t.toOrderHom i = 0 then left i else right (s.toOrderHom i))
    generalize t.toOrderHom i = e
    match e with
    | 0 => exact (joinChain_obj_left σ i).symm
    | 1 => exact (joinChain_obj_right σ _).symm
  refine CategoryTheory.Functor.hext hobj fun i i' f ↦ ?_
  have key : ∀ {A A' B B' : Join K (Fin (n + 1))} (g : A ⟶ A') (g' : B ⟶ B') (j : Fin (n + 1)),
      A = B → A' = B' → A' = .right j → HEq g g' := by
    intro A A' B B' g g' j e e' ej
    subst e e' ej
    rw [(hom_right_subsingleton A j).elim g g']
  rcases Fin.exists_fin_two.1 ⟨t.toOrderHom i', rfl⟩ with hi' | hi'
  · have hi : t.toOrderHom i = 0 :=
      le_antisymm ((t.toOrderHom.monotone (leOfHom f)).trans hi'.le) (Fin.zero_le _)
    refine HEq.trans ?_ (HEq.trans (CategoryTheory.Functor.hcongr_hom (leftIncl_joinChain σ) f).symm
      (map_heq (joinChain σ) _ _ ?_ ?_))
    · have aux : ∀ {x y : (K × Fin (n + 1)) × Fin 2} (φ : x ⟶ y), x.2 = 0 → y.2 = 0 →
          HEq ((Cyl.topIncl ⋙ Cyl.foldFirst (K := K) (r := n)).map φ)
            ((Join.inclLeft K (Fin (n + 1))).map φ.1.1) := by
        rintro ⟨x, _⟩ ⟨y, _⟩ φ rfl rfl
        rfl
      exact aux (P.map f) hi hi'
    · exact (if_pos hi).symm
    · exact (if_pos hi').symm
  · refine key _ _ (s.toOrderHom i') (hobj i) (hobj i') ?_
    change Cyl.foldFirst.obj (Cyl.topObj ((σ.obj i', s.toOrderHom i'), t.toOrderHom i')) = _
    rw [hi']
    rfl

/-- The vertex of a colimit cone over a point is strongly initial in the slim slice. -/
theorem isStronglyInitial_slimOfJoin {T : SSet.{max u v}} (hT : IsTerminal T) (π : C ⟶ T)
    {F : nerve (Join K (Fin 1)) ⟶ C} (hF : IsColimitOver π F) :
    IsStronglyInitial
      (slimOfJoin (p := nerveMap (Join.inclLeft K (Fin 1)) ≫ F) F rfl) := by
  intro n φ hφ
  let R := rim K (n + 1)
  have hy : ∀ {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj (n + 1) a),
      chainOf κ y ∈ R.obj (op b) → MissesRight y := fun κ y ⟨l, hl⟩ ↦
    ⟨l, fun t e ↦ hl t ((congrArg (joinChain κ).obj e).trans (joinChain_obj_right κ l))⟩
  have hθ : ∀ {b : SimplexCategory} (θ : b ⟶ ⦋n + 1⦌),
      rightOf (K := K) θ ∈ R.obj (op b) → Misses θ := fun θ ⟨l, hl⟩ ↦
    ⟨l, fun t e ↦ hl t (congrArg Join.right e)⟩
  obtain ⟨g, hgval, hgapex⟩ := exists_hom_of_pieces R
    (fun κ y h ↦ boundaryValue φ κ y (hy κ y h))
    (fun θ h ↦ (φ.app _ (hθ θ h).simplex).1.2)
    (fun κ y g h _ ↦ (boundaryData φ).val_comp κ y (hy κ y h) g)
    (fun f κ y h _ ↦ (boundaryData φ).val_map f κ y (hy _ y h))
    (fun {a b} κ θ h h' ↦ by
      refine (boundaryValue_eq φ κ _ _ (l := b.len) θ (hθ θ h') (rightIncl b.len a)
        (rightIncl_joinMapRight θ)).trans ?_
      exact family_right (φ.app _ (hθ θ h').simplex) (op a) κ)
    (fun {b c} θ g h h' ↦ by
      refine Eq.trans ?_
        (congrArg (fun x ↦ x.1.2) (NatTrans.naturality_apply φ g.op (hθ θ h).simplex))
      exact congrArg (fun x ↦ (φ.app (op c) x).1.2) (Subtype.ext
        (stdSimplex.ext _ _ fun _ ↦ rfl)))
  -- the map restricts to the cone
  let θ₀ : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0
  have hθ₀ : Misses θ₀ :=
    ⟨Fin.last _, fun _ e ↦ absurd (congrArg Fin.val e) (by simp [θ₀])⟩
  have hc : φ.app (op ⦋0⦌) hθ₀.simplex =
      slimOfJoin (p := nerveMap (Join.inclLeft K (Fin 1)) ≫ F) F rfl :=
    (congrArg (φ.app _) (Subtype.ext (stdSimplex.ext _ _ fun _ ↦ rfl))).trans hφ
  have hzero : inclZero K (n + 1) =
      Join.mapPair (𝟭 K) (SimplexCategory.toCat.map θ₀).toFunctor :=
    congrArg (Join.mapPair (𝟭 K)) (CategoryTheory.Functor.ext (fun _ ↦ rfl)
      fun _ _ _ ↦ Subsingleton.elim _ _)
  have hgF : toRim n ≫ g = F := by
    refine (cancel_epi (Subcomplex.topIso (nerve (Join K (Fin 1)))).hom).1
      (hom_ext_pieces ⊤ (fun {a b} κ y _ ↦ ?_) fun {b} θ _ ↦ ?_)
    · have e : ((toRim (K := K) n).app (op b) (chainOf κ y)).1 =
          chainOf κ (y ≫ joinMapRight a θ₀) :=
        ((congrArg (fun Φ ↦ (chainOf κ y : ComposableArrows _ b.len) ⋙ Φ) hzero).trans
          (congrArg ((nerve (Join K (Fin (n + 2)))).map y.op)
            (joinMapRight_joinChain θ₀ κ).symm)).trans (map_chainOf κ (joinMapRight a θ₀) y)
      change g.app (op b) ((toRim n).app (op b) (chainOf κ y)) = F.app (op b) (chainOf κ y)
      have hm : chainOf κ (y ≫ joinMapRight a θ₀) ∈ R.obj (op b) :=
        e ▸ ((toRim (K := K) n).app (op b) (chainOf κ y)).2
      refine (congrArg (g.app (op b)) (Subtype.ext e :
        (toRim (K := K) n).app (op b) (chainOf κ y) = ⟨_, hm⟩)).trans ?_
      refine ((hgval κ _ hm).trans (boundaryValue_eq φ κ _ _ θ₀ hθ₀ y rfl)).trans ?_
      refine (congrArg (C.map y.op)
        (congrArg (fun x : (slimSlice _) _⦋0⦌ ↦ (family x).app (op a) κ) hc)).trans ?_
      exact (NatTrans.naturality_apply F y.op (joinChain (n := 0) κ)).symm
    · have e : ((toRim (K := K) n).app (op b) (rightOf θ)).1 = rightOf (θ ≫ θ₀) :=
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i i' _ ↦
          (hom_right_subsingleton _ ((θ ≫ θ₀).toOrderHom i')).elim _ _
      change g.app (op b) ((toRim n).app (op b) (rightOf θ)) = F.app (op b) (rightOf θ)
      have hm : rightOf (θ ≫ θ₀) ∈ R.obj (op b) :=
        e ▸ ((toRim (K := K) n).app (op b) (rightOf θ)).2
      refine (congrArg (g.app (op b)) (Subtype.ext e :
        (toRim (K := K) n).app (op b) (rightOf θ) = ⟨_, hm⟩)).trans ((hgapex _ hm).trans ?_)
      refine (congrArg (fun σ ↦ (φ.app (op b) σ).1.2)
        (Subtype.ext (stdSimplex.ext _ _ fun _ ↦ rfl) :
          (hθ _ hm).simplex = (∂Δ[n + 1] : SSet.{max u v}).map θ.op hθ₀.simplex)).trans ?_
      refine (congrArg (fun x ↦ x.1.2) (NatTrans.naturality_apply φ θ.op hθ₀.simplex)).trans ?_
      refine (congrArg (C.map θ.op)
        (congrArg (fun x : (slimSlice _) _⦋0⦌ ↦ x.1.2) hc)).trans ?_
      exact (NatTrans.naturality_apply F θ.op _).symm
  obtain ⟨G, hG, -⟩ := hF n g (hT.from _) (hT.hom_ext _ _) hgF
  have hval : ∀ {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj (n + 1) a)
      (h : chainOf κ y ∈ R.obj (op b)),
      G.app (op b) (chainOf κ y) = boundaryValue φ κ y (hy κ y h) := fun κ y h ↦
    (congrArg (fun ψ : (R : SSet.{max u v}) ⟶ C ↦ ψ.app _ ⟨_, h⟩) hG).trans (hgval κ y h)
  have hGp : nerveMap (Join.inclLeft K (Fin (n + 2))) ≫ G =
      nerveMap (Join.inclLeft K (Fin 1)) ≫ F := by
    ext ⟨a⟩ κ
    have e : chainOf κ (𝟙 a ≫ leftIncl (n + 1) a) =
        (nerveMap (Join.inclLeft K (Fin (n + 2)))).app _ κ :=
      (chainOf_leftIncl κ (𝟙 a)).trans
        (congrArg ((nerveMap (Join.inclLeft K (Fin (n + 2)))).app _) ((nerve K).map_id_apply _ κ))
    have h : chainOf κ (𝟙 a ≫ leftIncl (n + 1) a) ∈ R.obj (op a) := by
      rw [e]
      exact ⟨0, fun _ ↦ nofun⟩
    refine (congrArg (G.app (op a)) e.symm).trans ((hval κ _ h).trans ?_)
    exact (boundaryValue_left φ κ (𝟙 a) _).trans (C.map_id_apply _ _)
  refine ⟨SSet.yonedaEquiv.symm (slimOfJoin G hGp), ?_⟩
  ext ⟨b⟩ σ
  let θ : b ⟶ ⦋n + 1⦌ := stdSimplex.objEquiv σ.1
  obtain ⟨l, hl⟩ := not_forall.1 σ.2
  have hσ : Misses θ := ⟨l, fun t e ↦ hl ⟨t, e⟩⟩
  have hsimp : hσ.simplex = σ := Subtype.ext (stdSimplex.objEquiv.symm_apply_apply σ.1)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · refine SSet.hom_ext fun ⟨a⟩ ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
    change C.map (joinMapRight a θ).op (G.app _ (joinChain κ)) =
      (family (φ.app (op b) σ)).app (op a) κ
    have h : chainOf κ (joinMapRight a θ) ∈ R.obj (op (joinObj b.len a)) := ⟨l, fun t ↦ by
      change (joinChain κ).obj ((joinMapRight a θ).toOrderHom t) ≠ _
      obtain ⟨i, hi⟩ | ⟨i, hi⟩ := exists_left_or_right (m := a.len) (n := b.len) t
      · exact fun e ↦ absurd (((congrArg (joinChain κ).obj (hi.symm ▸ joinMapRight_left θ i)).trans
          (joinChain_obj_left κ i)).symm.trans e) nofun
      · exact fun e ↦ hl ⟨i, Join.right.inj (((congrArg (joinChain κ).obj
          (hi.symm ▸ joinMapRight_right θ i)).trans (joinChain_obj_right κ _)).symm.trans e)⟩⟩
    refine (NatTrans.naturality_apply G (joinMapRight a θ).op (joinChain κ)).symm.trans ?_
    refine (hval κ _ h).trans ?_
    refine (boundaryValue_eq φ κ _ _ (l := b.len) θ hσ (𝟙 _) (Category.id_comp _)).trans ?_
    refine (C.map_id_apply _ _).trans ?_
    exact congrArg (fun x ↦ (family (φ.app (op b) x)).app (op a) κ) hsimp
  · change C.map θ.op (G.app _ (Join.inclRight K (Fin (n + 2)) : ComposableArrows _ (n + 1))) = _
    refine (NatTrans.naturality_apply G θ.op _).symm.trans ?_
    have h : rightOf (K := K) θ ∈ R.obj (op b) :=
      ⟨l, fun t e ↦ hl ⟨t, Join.right.inj e⟩⟩
    refine ((congrArg (fun ψ : (R : SSet.{max u v}) ⟶ C ↦ ψ.app _ ⟨_, h⟩) hG).trans
      (hgapex θ h)).trans ?_
    exact congrArg (fun x ↦ (φ.app (op b) x).1.2) hsimp

variable [Quasicategory C]

/-- **A colimit cone over a point gives a colimit cocone.** -/
theorem isColimitCocone_of_isColimitOver {T : SSet.{max u v}} (hT : IsTerminal T) (π : C ⟶ T)
    {F : nerve (Join K (Fin 1)) ⟶ C} (hF : IsColimitOver π F) :
    IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0)) := by
  obtain ⟨h, -, hh, he⟩ := exists_isColimitCocone (isStronglyInitial_slimOfJoin hT π hF)
  have hapex : apex (slimOfJoin (p := nerveMap (Join.inclLeft K (Fin 1)) ≫ F) F rfl) =
      F.app _ (rightVertex K 0 0) :=
    congrArg (F.app _) (ComposableArrows.ext₀ rfl)
  suffices e : cylinder K ≫ F = h by
    rw [e, ← hapex]
    exact hh
  ext ⟨b⟩ ⟨σ, t⟩
  let z : (Δ[0] : SSet.{max u v}).obj (op b) :=
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K ⟶ Δ[0]).app _ σ
  refine Eq.trans ?_ (congrArg (fun ψ : (nerve K ⊗ Δ[0]) ⊗ Δ[1] ⟶ C ↦
    ψ.app (op b) ((σ, z), t)) he).symm
  refine Eq.trans (congrArg (F.app (op b)) (Eq.trans ?_
    (fat_app_eq_chainOf σ (stdSimplex.objEquiv z) (stdSimplex.objEquiv t)))) ?_
  · exact congrArg₂ (fun x y ↦ (fat K 0).app (op b) ((σ, x), y))
      (stdSimplex.objEquiv.symm_apply_apply z).symm (stdSimplex.objEquiv.symm_apply_apply t).symm
  · exact NatTrans.naturality_apply F (Canon.RelativeJoin.collapse (stdSimplex.objEquiv z)
      (stdSimplex.objEquiv t)).op (joinChain (n := 0) σ)

/-- **Colimit cones over a point are the cones whose cocones are colimit cocones.** -/
theorem isColimitOver_iff_isColimitCocone {T : SSet.{max u v}} (hT : IsTerminal T) (π : C ⟶ T)
    {F : nerve (Join K (Fin 1)) ⟶ C} :
    IsColimitOver π F ↔ IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0)) :=
  ⟨isColimitCocone_of_isColimitOver hT π, isColimitOver_of_isColimitCocone hT π⟩

end InfinityCat.NerveCone
