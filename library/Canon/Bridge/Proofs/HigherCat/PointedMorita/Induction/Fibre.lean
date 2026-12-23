import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomotopyFibre
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Invariance
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.TensorPullback
import Canon.Lemmas.HigherCat.Suspension

/-!
# Spaces of arrows of homotopy fibres

For a map `φ : A ⟶ B` of (n+1)-uple simplicial spaces the pullback-hom map goes from `A_1` to the
homotopy fibre product of `B_1` and `A_0 × A_0` over `B_0 × B_0`. The spaces of arrows of a
homotopy fibre of `φ` are homotopy fibres of this map, up to levelwise weak equivalences.

## Main results

* `HigherCat.Bridge.exists_eqvGen_homSpace_of_isHomotopyPullback`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Maps to the constant diagram on a point are equal. -/
theorem point_hom_ext {X : NUpleSimplicialSpace.{u} n} (α β : X ⟶ point n) : α = β :=
  NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The degenerate images of an object at the levels with a given first index. -/
def curryPoint (B : NUpleSimplicialSpace.{u} (n + 1)) (p : B.Obj) (a : SimplexCategoryᵒᵖ) :
    point n ⟶ B.curry.obj a where
  app K := (pointMap B p).app (op ((consFunctor n).obj (a.unop, K.unop)))
  naturality K L ψ := (pointMap B p).naturality
    ((consFunctor n).map ((𝟙 a.unop, ψ.unop) :
      ((a.unop, L.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (a.unop, K.unop))).op

variable {A B : NUpleSimplicialSpace.{u} (n + 1)} (φ : A ⟶ B)

/-- The source and the target of the arrows. -/
abbrev endpoints (A : NUpleSimplicialSpace.{u} (n + 1)) :
    A.curry.obj (op ⦋1⦌) ⟶ A.curry.obj (op ⦋0⦌) ⊗ A.curry.obj (op ⦋0⦌) :=
  lift (A.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (A.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The endpoints are natural. -/
theorem endpoints_naturality :
    (curryMap φ).app (op ⦋1⦌) ≫ endpoints B =
      endpoints A ≫ ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) := by
  rw [comp_lift, lift_map, ← NatTrans.naturality, ← NatTrans.naturality]

/-- The target of the pullback-hom map in the first direction. -/
noncomputable abbrev pullbackHomTarget : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (endpoints B) ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌))

/-- The pullback-hom map in the first direction: an arrow goes to its image and its endpoints. -/
noncomputable def pullbackHom : A.curry.obj (op ⦋1⦌) ⟶ pullbackHomTarget φ :=
  hoPullbackFunctor.lift (endpoints_naturality φ)

/-- The levelwise homotopy fibre products of diagrams of Kan complexes are Kan complexes. -/
theorem kanComplex_hoPullbackFunctor {J : Type*} [Category J] {P Q R : J ⥤ SSet.{u}}
    [∀ K, SSet.KanComplex (P.obj K)] [∀ K, SSet.KanComplex (Q.obj K)]
    [∀ K, SSet.KanComplex (R.obj K)] (f : P ⟶ R) (g : Q ⟶ R) (K : J) :
    SSet.KanComplex ((hoPullbackFunctor f g).obj K) :=
  kanComplex_hoPullback (f.app K) (g.app K)

/-- Levelwise homotopy fibre products take three homotopy cartesian squares of diagrams to one. -/
theorem isWeakEquivalence_hoPullbackFunctor_lift_app {J : Type*} [Category J]
    {X Y Z X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : J ⥤ SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f₀ : X₀ ⟶ Z₀}
    {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    {a₁ : X₁ ⟶ X₀} {b₁ : Y₁ ⟶ Y₀} {c₁ : Z₁ ⟶ Z₀} {a₂ : X₂ ⟶ X₀} {b₂ : Y₂ ⟶ Y₀} {c₂ : Z₂ ⟶ Z₀}
    {p₁ : X ⟶ X₁} {p₂ : X ⟶ X₂} {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂} {r₁ : Z ⟶ Z₁} {r₂ : Z ⟶ Z₂}
    (hp₁ : f ≫ r₁ = p₁ ≫ f₁) (hq₁ : g ≫ r₁ = q₁ ≫ g₁) (hp₂ : f ≫ r₂ = p₂ ≫ f₂)
    (hq₂ : g ≫ r₂ = q₂ ≫ g₂) (hf₁ : f₁ ≫ c₁ = a₁ ≫ f₀) (hg₁ : g₁ ≫ c₁ = b₁ ≫ g₀)
    (hf₂ : f₂ ≫ c₂ = a₂ ≫ f₀) (hg₂ : g₂ ≫ c₂ = b₂ ≫ g₀)
    (w : hoPullbackFunctor.map p₁ q₁ r₁ hp₁ hq₁ ≫ hoPullbackFunctor.map a₁ b₁ c₁ hf₁ hg₁ =
      hoPullbackFunctor.map p₂ q₂ r₂ hp₂ hq₂ ≫ hoPullbackFunctor.map a₂ b₂ c₂ hf₂ hg₂) (K : J)
    [SSet.KanComplex (X.obj K)] [SSet.KanComplex (Y.obj K)] [SSet.KanComplex (Z.obj K)]
    [SSet.KanComplex (X₀.obj K)] [SSet.KanComplex (Y₀.obj K)] [SSet.KanComplex (Z₀.obj K)]
    [SSet.KanComplex (X₁.obj K)] [SSet.KanComplex (Y₁.obj K)] [SSet.KanComplex (Z₁.obj K)]
    [SSet.KanComplex (X₂.obj K)] [SSet.KanComplex (Y₂.obj K)] [SSet.KanComplex (Z₂.obj K)]
    (hX : IsHomotopyPullback (p₁.app K) (p₂.app K) (a₁.app K) (a₂.app K))
    (hY : IsHomotopyPullback (q₁.app K) (q₂.app K) (b₁.app K) (b₂.app K))
    (hZ : IsHomotopyPullback (r₁.app K) (r₂.app K) (c₁.app K) (c₂.app K)) :
    IsWeakEquivalence ((hoPullbackFunctor.lift w).app K) :=
  isWeakEquivalence_lift_hoPullback_map (congrArg (fun t => t.app K) hp₁)
    (congrArg (fun t => t.app K) hq₁) (congrArg (fun t => t.app K) hp₂)
    (congrArg (fun t => t.app K) hq₂) (congrArg (fun t => t.app K) hf₁)
    (congrArg (fun t => t.app K) hg₁) (congrArg (fun t => t.app K) hf₂)
    (congrArg (fun t => t.app K) hg₂) hX.isWeakEquivalence_lift hY.isWeakEquivalence_lift
    hZ.isWeakEquivalence_lift (congrArg (fun t => t.app K) w)

/-- A map from the point is the degenerate image of its value. -/
theorem exists_eq_pointMap {X : NUpleSimplicialSpace.{u} n} (q : point n ⟶ X) :
    ∃ p, q = pointMap X p := by
  refine ⟨(q.app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.ext (funext fun K => SSet.yonedaEquiv.injective ?_)⟩
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  exact (congrArg SSet.yonedaEquiv ((Category.id_comp _).symm.trans
    (q.naturality (toZero K.unop).op))).trans (SSet.yonedaEquiv_comp _ _)

/-- The space of arrows of a homotopy fibre of `φ` is linked to a homotopy fibre of the
pullback-hom map. -/
theorem exists_eqvGen_homSpace_of_isHomotopyPullback (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) {F : NUpleSimplicialSpace.{u} (n + 1)}
    (kF : ∀ K, SSet.KanComplex (F.obj K)) (ι : F ⟶ A) (p : B.Obj)
    (w : ι ≫ φ = toTerminal F ≫ pointMap B p)
    (h : ∀ K, IsHomotopyPullback (ι.app K) ((toTerminal F).app K) (φ.app K) ((pointMap B p).app K))
    (x y : F.Obj) :
    ∃ e, Relation.EqvGen LevelwiseLink (F.homSpace x y)
      (hoPullbackFunctor (pullbackHom φ) (pointMap _ e)) := by
  let a₁ := (curryMap φ).app (op ⦋1⦌)
  let a₀ := (curryMap φ).app (op ⦋0⦌)
  let i₁ := (curryMap ι).app (op ⦋1⦌)
  let i₀ := (curryMap ι).app (op ⦋0⦌)
  let xy := lift (A.objPoint (objMap ι x)) (A.objPoint (objMap ι y))
  have hz : ∀ z : F.Obj, objMap φ (objMap ι z) = p := fun z => by
    refine (congrArg (fun t => (t.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) z) w).trans ?_
    let q : (Δ[0] : SSet.{u}) _⦋0⦌ := ((toTerminal F).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) z
    show (SSet.const ((B.map (toZero (zeroIndex (n + 1))).op).app (op ⦋0⦌) p) :
      Δ[0] ⟶ B.obj (op (zeroIndex (n + 1)))).app (op ⦋0⦌) q = p
    rw [show toZero (zeroIndex (n + 1)) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id, B.map_id,
      show q = SSet.yonedaEquiv (𝟙 _) from
        SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const p))
  have hxy : xy ≫ (a₀ ⊗ₘ a₀) = curryPoint B p (op ⦋1⦌) ≫ endpoints B := by
    rw [lift_map, comp_lift, objPoint_comp_curryMap, objPoint_comp_curryMap, hz x, hz y]
    congr 1 <;> refine NatTrans.ext (funext fun K => ?_) <;>
      exact (Category.id_comp _).symm.trans ((pointMap B p).naturality
        ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ _, 𝟙 K.unop) :
          ((⦋0⦌, K.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K.unop))).op)
  have hP : endpoints F ≫ (i₀ ⊗ₘ i₀) = i₁ ≫ endpoints A := (endpoints_naturality ι).symm
  have hP' : lift (F.objPoint x) (F.objPoint y) ≫ (i₀ ⊗ₘ i₀) = xy ≫ 𝟙 _ := by
    rw [lift_map, Category.comp_id, objPoint_comp_curryMap, objPoint_comp_curryMap]
  have hAC : endpoints A ≫ (a₀ ⊗ₘ a₀) = a₁ ≫ endpoints B := (endpoints_naturality φ).symm
  have sq : ∀ a : SimplexCategoryᵒᵖ,
      (curryMap ι).app a ≫ (curryMap φ).app a = toTerminal _ ≫ curryPoint B p a := fun a =>
    NatTrans.ext (funext fun K =>
      congrArg (fun t => t.app (op ((consFunctor n).obj (a.unop, K.unop)))) w)
  have hc : (i₀ ⊗ₘ i₀) ≫ (a₀ ⊗ₘ a₀) = toTerminal _ ≫ curryPoint B p (op ⦋1⦌) ≫ endpoints B := by
    rw [← hxy]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    all_goals
      simp only [Category.assoc, tensorHom_fst, tensorHom_snd, tensorHom_fst_assoc,
        tensorHom_snd_assoc, xy, lift_map, lift_fst, lift_snd, objPoint_comp_curryMap, hz, a₀, i₀]
      rw [sq, ← Category.assoc, point_hom_ext (_ ≫ toTerminal _) (toTerminal _)]
      rfl
  let u : F.homSpace x y ⟶ hoPullbackFunctor (endpoints A) (𝟙 _) :=
    hoPullbackFunctor.map i₁ xy (i₀ ⊗ₘ i₀) hP hP'
  let v : F.homSpace x y ⟶ hoPullbackFunctor (𝟙 (point n)) (𝟙 (point n)) :=
    hoPullbackFunctor.map (toTerminal _) (𝟙 _) (toTerminal _) (point_hom_ext _ _)
      (point_hom_ext _ _)
  let mA : hoPullbackFunctor (endpoints A) (𝟙 _) ⟶ pullbackHomTarget φ :=
    hoPullbackFunctor.map a₁ (𝟙 _) (a₀ ⊗ₘ a₀) hAC rfl
  let mB : hoPullbackFunctor (𝟙 (point n)) (𝟙 (point n)) ⟶ pullbackHomTarget φ :=
    hoPullbackFunctor.map (curryPoint B p (op ⦋1⦌)) xy (curryPoint B p (op ⦋1⦌) ≫ endpoints B)
      (Category.id_comp _) ((Category.id_comp _).trans hxy.symm)
  have wuv : u ≫ mA = v ≫ mB :=
    hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ (sq (op ⦋1⦌))
      ((Category.comp_id _).trans (Category.id_comp _).symm) hc
  have : ∀ a K, SSet.KanComplex ((F.curry.obj a).obj K) := fun a K => kF _
  have : ∀ a K, SSet.KanComplex ((A.curry.obj a).obj K) := fun a K => kA _
  have : ∀ a K, SSet.KanComplex ((B.curry.obj a).obj K) := fun a K => kB _
  have : ∀ K, SSet.KanComplex ((F.curry.obj (op ⦋0⦌) ⊗ F.curry.obj (op ⦋0⦌)).obj K) := fun K =>
    kanComplex_tensor ((F.curry.obj (op ⦋0⦌)).obj K) ((F.curry.obj (op ⦋0⦌)).obj K)
  have : ∀ K, SSet.KanComplex ((A.curry.obj (op ⦋0⦌) ⊗ A.curry.obj (op ⦋0⦌)).obj K) := fun K =>
    kanComplex_tensor ((A.curry.obj (op ⦋0⦌)).obj K) ((A.curry.obj (op ⦋0⦌)).obj K)
  have : ∀ K, SSet.KanComplex ((B.curry.obj (op ⦋0⦌) ⊗ B.curry.obj (op ⦋0⦌)).obj K) := fun K =>
    kanComplex_tensor ((B.curry.obj (op ⦋0⦌)).obj K) ((B.curry.obj (op ⦋0⦌)).obj K)
  have : ∀ {m : ℕ} (K : (Fin m → SimplexCategory)ᵒᵖ), SSet.KanComplex ((point.{u} m).obj K) :=
    fun _ => kanComplex_stdSimplex_zero
  have kT := kanComplex_hoPullbackFunctor (endpoints B) (a₀ ⊗ₘ a₀)
  have := kanComplex_hoPullbackFunctor (endpoints A) (𝟙 (A.curry.obj (op ⦋0⦌) ⊗ _))
  have := kanComplex_hoPullbackFunctor (𝟙 (point.{u} n)) (𝟙 _)
  have kQ := kanComplex_hoPullbackFunctor mA mB
  have hQ : LevelwiseLink (F.homSpace x y) (hoPullbackFunctor mA mB) := by
    refine ⟨kanComplex_homSpace_obj kF x y, kQ, hoPullbackFunctor.lift wuv, fun K => ?_⟩
    have wY : xy.app K ≫ (𝟙 (A.curry.obj (op ⦋0⦌) ⊗ A.curry.obj (op ⦋0⦌)) : _ ⟶ _).app K =
        (𝟙 (point.{u} n) : _ ⟶ _).app K ≫ xy.app K :=
      (Category.comp_id _).trans (Category.id_comp _).symm
    have hh := isHomotopyPullback_tensorHom (h (op ((consFunctor n).obj (⦋0⦌, K.unop))))
    have hY : IsWeakEquivalence (hoPullback.lift wY) :=
      IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isIso _ _)
        ((hoPullback.lift_snd _).symm ▸ isWeakEquivalence_id _)
    have wZ := congrArg (fun t => t.app K) hc
    refine isWeakEquivalence_hoPullbackFunctor_lift_app _ _ _ _ _ _ _ _ wuv K
      (h (op ((consFunctor n).obj (⦋1⦌, K.unop)))) (.of_isWeakEquivalence_lift wY hY) ?_
    let d : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[0] := lift (𝟙 _) (𝟙 _)
    have : IsIso d := ⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso d) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_
      wZ hh.w).2 hh
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (Category.comp_id _).trans ?_
      rw [← hxy, NatTrans.comp_app]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact congrArg (fun t => t.app K) (((objPoint_comp_curryMap φ (objMap ι x)).trans
          (congrArg B.objPoint (hz x))))
      · exact congrArg (fun t => t.app K) (((objPoint_comp_curryMap φ (objMap ι y)).trans
          (congrArg B.objPoint (hz y))))
  let lA : A.curry.obj (op ⦋1⦌) ⟶ hoPullbackFunctor (endpoints A) (𝟙 _) :=
    hoPullbackFunctor.lift (a := 𝟙 _) (b := endpoints A)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  let lB : point n ⟶ hoPullbackFunctor (𝟙 (point n)) (𝟙 (point n)) :=
    hoPullbackFunctor.lift (a := 𝟙 _) (b := 𝟙 _) rfl
  obtain ⟨e, he⟩ := exists_eq_pointMap (lB ≫ mB)
  have h₁ : pullbackHom φ ≫ 𝟙 _ = lA ≫ mA := (Category.comp_id _).trans
    ((Category.id_comp _).symm.trans (hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ (𝟙 _)
      (endpoints_naturality φ) rfl ((Category.comp_id _).trans (Category.id_comp _).symm)).symm)
  have h₂ : pointMap _ e ≫ 𝟙 _ = lB ≫ mB := (Category.comp_id _).trans he.symm
  refine ⟨e, .trans _ _ _ (.rel _ _ hQ) (.symm _ _ (.rel _ _
    ⟨kanComplex_hoPullbackFunctor _ _, kQ, hoPullbackFunctor.map lA lB (𝟙 _) h₁ h₂,
      fun K => ?_⟩))⟩
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f' := mA.app K) (g' := mB.app K)
    (α := lA.app K) (β := lB.app K) ?_ ?_ (isWeakEquivalence_id _)
    (congrArg (fun t => t.app K) h₁) (congrArg (fun t => t.app K) h₂)
  · refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isIso _ _) ?_
    have e : lA ≫ hoPullbackFunctor.fst _ _ = 𝟙 _ :=
      NatTrans.ext (funext fun K => hoPullback.lift_fst (congrArg (fun t => t.app K)
        ((Category.id_comp _).trans (Category.comp_id (endpoints A)).symm)))
    exact Eq.mpr (congrArg IsWeakEquivalence (congrArg (fun t => t.app K) e))
      (isWeakEquivalence_id _)
  · have : IsIso ((𝟙 (point.{u} n) : point n ⟶ _).app K) := inferInstance
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isIso _ _) ?_
    have e : lB ≫ hoPullbackFunctor.fst _ _ = 𝟙 _ := point_hom_ext _ _
    exact Eq.mpr (congrArg IsWeakEquivalence (congrArg (fun t => t.app K) e))
      (isWeakEquivalence_id _)

end HigherCat.Bridge
