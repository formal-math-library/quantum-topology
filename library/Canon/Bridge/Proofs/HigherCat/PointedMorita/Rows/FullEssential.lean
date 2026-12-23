import Canon.Bridge.Proofs.FactorizationHomology.Agree.FullParts
import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# Full parts of categorical equivalences

A map of quasicategories with relative lifts up to invertible homotopy restricts to one between
full parts, as soon as every vertex of the full part downstairs is equivalent to the image of one
of the full part upstairs. Nothing is asked of the vertices upstairs outside the part.

## Main results

* `SSet.hasHomotopyLifts_fullPartMap`
* `SSet.isCategoricalEquivalence_fullPartMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {X Y S : SSet.{u}}

/-- Two maps from subcomplexes which agree where they meet glue. -/
theorem exists_desc_sup (P Q : S.Subcomplex) (f : (P : SSet.{u}) ⟶ Y) (g : (Q : SSet.{u}) ⟶ Y)
    (h : ∀ {m} (x : S.obj m) (hP : x ∈ P.obj m) (hQ : x ∈ Q.obj m),
      f.app m ⟨x, hP⟩ = g.app m ⟨x, hQ⟩) :
    ∃ k : ((P ⊔ Q : S.Subcomplex) : SSet.{u}) ⟶ Y,
      (∀ {m} (x : S.obj m) (hP : x ∈ P.obj m), k.app m ⟨x, Or.inl hP⟩ = f.app m ⟨x, hP⟩) ∧
        ∀ {m} (x : S.obj m) (hQ : x ∈ Q.obj m), k.app m ⟨x, Or.inr hQ⟩ = g.app m ⟨x, hQ⟩ := by
  obtain ⟨k, hk₁, hk₂⟩ := exists_cylinder_desc P Q (snd _ _ ≫ f) (snd _ _ ≫ g)
    fun _ x hP hQ ↦ h x hP hQ
  exact ⟨lift (const (stdSimplex.const 1 0 _)) (𝟙 _) ≫ k, fun x hP ↦ hk₁ _ x hP,
    fun x hQ ↦ hk₂ _ x hQ⟩

/-- The simplex of a constant time in an edge is the degenerate simplex at its start. -/
theorem app_const_zero_of_edge {x y : Y _⦋0⦌} (e : Edge x y) (m : SimplexCategoryᵒᵖ) :
    (yonedaEquiv.symm e.edge).app m (stdSimplex.const 1 0 m) =
      Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op x := by
  refine Eq.trans ?_ (congrArg (Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op) e.src_eq)
  refine Eq.trans ?_ (Y.map_comp_apply (SimplexCategory.δ (1 : Fin 2)).op
    (SimplexCategory.const m.unop ⦋0⦌ 0).op e.edge)
  exact congrArg (fun g => Y.map g e.edge) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))

/-- The simplex of a constant time in an edge is the degenerate simplex at its end. -/
theorem app_const_one_of_edge {x y : Y _⦋0⦌} (e : Edge x y) (m : SimplexCategoryᵒᵖ) :
    (yonedaEquiv.symm e.edge).app m (stdSimplex.const 1 1 m) =
      Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op y := by
  refine Eq.trans ?_ (congrArg (Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op) e.tgt_eq)
  refine Eq.trans ?_ (Y.map_comp_apply (SimplexCategory.δ (0 : Fin 2)).op
    (SimplexCategory.const m.unop ⦋0⦌ 0).op e.edge)
  exact congrArg (fun g => Y.map g e.edge) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))

variable [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y} {P : X _⦋0⦌ → Prop}
  {Q : Y _⦋0⦌ → Prop}

omit [Quasicategory X] [Quasicategory Y] in
/-- A map with relative lifts up to invertible homotopy restricts to one between full parts if
every vertex of the part downstairs is equivalent to the image of one of the part upstairs. -/
theorem hasHomotopyLifts_fullPartMap (hf : HasHomotopyLifts f)
    (hPQ : ∀ a, P a → Q (f.app _ a))
    (hs : ∀ q, Q q → ∃ (a : X _⦋0⦌) (e : Edge (f.app _ a) q), P a ∧ IsEquivalenceEdge_o e) :
    HasHomotopyLifts (fullPartMap f hPQ) := by
  intro A B i _ a b H hH
  let ι := (X.fullSubcomplex_o P).ι
  let ι' := (Y.fullSubcomplex_o Q).ι
  let first : ∀ m : SimplexCategoryᵒᵖ, B.obj m → B _⦋0⦌ := fun m x =>
    B.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x
  let deg : ∀ m : SimplexCategoryᵒᵖ, op ⦋0⦌ ⟶ m := fun m =>
    (SimplexCategory.const m.unop ⦋0⦌ 0).op
  have deg_comp : ∀ {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m'), deg m ≫ g = deg m' := fun g =>
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  have first_deg : ∀ (m : SimplexCategoryᵒᵖ) (v : B _⦋0⦌), first m (B.map (deg m) v) = v :=
    fun m v => (B.map_comp_apply _ _ v).symm.trans ((congrArg (fun k => B.map k v)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
        (B.map_id_apply _ v))
  let R := Subcomplex.range i
  let V : B.Subcomplex :=
    { obj := fun m => {x | ∃ v : B _⦋0⦌, v ∉ R.obj (op ⦋0⦌) ∧ x = B.map (deg m) v}
      map := fun {m m'} g => by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨v, hv, (B.map_comp_apply _ g v).symm.trans
          (congrArg (fun k => B.map k v) (deg_comp g))⟩ }
  choose z e hz he using fun v : B _⦋0⦌ =>
    hs (b.app _ v).1 (prop_of_mem_fullSubcomplex (b.app _ v).2)
  have hVfirst : ∀ {m m'} (g : m ⟶ m') (x : B.obj m), x ∈ V.obj m →
      first m' (B.map g x) = first m x := by
    rintro m m' g _ ⟨v, -, rfl⟩
    rw [← B.map_comp_apply, deg_comp, first_deg, first_deg]
  let aV : (V : SSet.{u}) ⟶ X :=
    { app := fun m => ↾fun x => X.map (deg m) (z (first m x.1))
      naturality := fun m m' g => ConcreteCategory.hom_ext _ _ fun x => by
        show X.map (deg m') (z (first m' (B.map g x.1))) = X.map g (X.map (deg m) (z (first m x.1)))
        rw [hVfirst g x.1 x.2, ← X.map_comp_apply, deg_comp] }
  let KV : Δ[1] ⊗ (V : SSet.{u}) ⟶ Y :=
    { app := fun m => ↾fun x => (yonedaEquiv.symm (e (first m x.2.1)).edge).app m x.1
      naturality := fun m m' g => ConcreteCategory.hom_ext _ _ fun x => by
        refine (congrArg (fun v => (yonedaEquiv.symm (e v).edge).app m'
          ((Δ[1] : SSet.{u}).map g x.1)) (hVfirst g x.2.1 x.2.2)).trans ?_
        exact NatTrans.naturality_apply (yonedaEquiv.symm (e _).edge) g x.1 }
  let r : (R : SSet.{u}) ⟶ A := inv (Subfunctor.toRange i)
  have disjoint : ∀ {m} (x : B.obj m), x ∈ R.obj m → x ∉ V.obj m := by
    rintro m x hR ⟨v, hv, rfl⟩
    exact hv (first_deg m v ▸ R.map _ hR)
  obtain ⟨a', ha'R, ha'V⟩ := exists_desc_sup R V (r ≫ a ≫ ι) aV
    fun x hR hV ↦ absurd hV (disjoint x hR)
  obtain ⟨k, hkR, hkV⟩ := exists_cylinder_desc R V ((β_ _ _).hom ≫ r ▷ Δ[1] ≫ H.h ≫ ι') KV
    fun _ x hR hV ↦ absurd hV (disjoint x hR)
  let b' : B ⟶ Y := b ≫ ι'
  let T := R ⊔ V
  have hr : ∀ {m} (x : B.obj m) (hR : x ∈ R.obj m), i.app m (r.app m ⟨x, hR⟩) = x := fun {m} x hR =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι i).symm : r ≫ i = R.ι) m) ⟨x, hR⟩
  have h₀ : ι₀ ≫ (β_ _ _).hom ≫ k = a' ≫ f := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, hR | hV⟩
    · refine (hkR _ x hR).trans ((congrArg (ι'.app m) (ConcreteCategory.congr_hom
        (NatTrans.congr_app H.h₀ m) (r.app m ⟨x, hR⟩))).trans ?_)
      exact (congrArg (f.app m) (ha'R x hR)).symm
    · refine (hkV _ x hV).trans (Eq.trans ?_ (congrArg (f.app m) (ha'V x hV)).symm)
      refine (app_const_zero_of_edge (e (first m x)) m).trans ?_
      exact (NatTrans.naturality_apply f (deg m) (z (first m x))).symm
  have h₁ : ι₁ ≫ (β_ _ _).hom ≫ k = T.ι ≫ b' := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨x, hR | hV⟩
    · refine (hkR _ x hR).trans ((congrArg (ι'.app m) (ConcreteCategory.congr_hom
        (NatTrans.congr_app H.h₁ m) (r.app m ⟨x, hR⟩))).trans ?_)
      exact congrArg (fun y => ι'.app m (b.app m y)) (hr x hR)
    · refine (hkV _ x hV).trans ?_
      obtain ⟨v, hv, rfl⟩ := hV
      refine (app_const_one_of_edge (e (first m (B.map (deg m) v))) m).trans ?_
      rw [first_deg]
      exact (NatTrans.naturality_apply (b ≫ ι') (deg m) v).symm
  let H' : Homotopy (a' ≫ f) (T.ι ≫ b') := Homotopy.ofCylinder ((β_ _ _).hom ≫ k) h₀ h₁
  have hH' : H'.IsInvertible := by
    rintro ⟨x, hR | hV⟩
    · refine isEquivalenceEdge_of_edge_eq (e := (H.track (r.app _ ⟨x, hR⟩)).map ι') ?_
        ((hH _).map fun I => I.map ι')
      refine Eq.trans ?_ (hkR (stdSimplex.objMk₁ 1) (Edge.id x).edge (R.map _ hR)).symm
      exact congrArg (fun y => ι'.app _ (H.h.app _ (y, stdSimplex.objMk₁ 1)))
        (NatTrans.naturality_apply r _ ⟨x, hR⟩).symm
    · refine isEquivalenceEdge_of_edge_eq (e := e x) ?_ (he x)
      refine Eq.trans ?_ (hkV (stdSimplex.objMk₁ 1) (Edge.id x).edge (V.map _ hV)).symm
      refine Eq.trans ?_ (congrArg (fun v => (yonedaEquiv.symm (e v).edge).app (op ⦋1⦌)
        (stdSimplex.objMk₁ 1)) ((hVfirst _ x hV).trans ((congrArg (fun g => B.map g x)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
            (B.map_id_apply _ x)))).symm
      refine (Y.map_id_apply _ _).symm.trans (congrArg (fun g => Y.map g (e x).edge)
        (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j <;> rfl)))))
  obtain ⟨z', K, hK, hza, hKH⟩ := hf T.ι a' b' H' hH'
  have hz' : ∀ v, P (z'.app _ v) := fun v => by
    by_cases hR : v ∈ R.obj (op ⦋0⦌)
    · rw [show z'.app _ v = (r ≫ a ≫ ι).app _ ⟨v, hR⟩ from (ConcreteCategory.congr_hom
        (NatTrans.congr_app hza _) ⟨v, Or.inl hR⟩).trans (ha'R v hR)]
      exact prop_of_mem_fullSubcomplex (a.app _ _).2
    · have hV : v ∈ V.obj (op ⦋0⦌) := ⟨v, hR, ((congrArg (fun g => B.map g v)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _) :
          deg (op ⦋0⦌) = 𝟙 _)).trans (B.map_id_apply _ v)).symm⟩
      rw [show z'.app _ v = X.map (deg _) (z (first _ v)) from (ConcreteCategory.congr_hom
        (NatTrans.congr_app hza _) ⟨v, Or.inr hV⟩).trans (ha'V v hV),
        show deg (op ⦋0⦌) = 𝟙 _ from
          Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), X.map_id_apply]
      exact hz _
  let zP : B ⟶ (X.fullSubcomplex_o P : SSet.{u}) := Subcomplex.lift z' (by
    rintro m _ ⟨x, rfl⟩ j
    exact (congrArg P (NatTrans.naturality_apply z' _ x)).mp (hz' _))
  let KQ : B ⊗ Δ[1] ⟶ (Y.fullSubcomplex_o Q : SSet.{u}) := Subcomplex.lift K.h (by
    rintro m _ ⟨x, rfl⟩ j
    refine (congrArg Q (NatTrans.naturality_apply K.h _ x)).mp ?_
    obtain ⟨v, t⟩ := (B ⊗ Δ[1]).map (SimplexCategory.const ⦋0⦌ m.unop j).op x
    obtain ⟨j', rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j'
    · exact (congrArg Q (ConcreteCategory.congr_hom (NatTrans.congr_app K.h₀ _) v)).mpr
        (hPQ _ (hz' v))
    · exact (congrArg Q (ConcreteCategory.congr_hom (NatTrans.congr_app K.h₁ _) v)).mpr
        (prop_of_mem_fullSubcomplex (b.app _ v).2))
  have hinv : ∀ {m} (y : A.obj m), r.app m ⟨i.app m y, ⟨y, rfl⟩⟩ = y := fun {m} y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.hom_inv_id (Subfunctor.toRange i)) m) y
  refine ⟨zP, Homotopy.ofCylinder KQ ((cancel_mono ι').1 K.h₀) ((cancel_mono ι').1 K.h₁),
    fun x => isEquivalenceEdge_fullSubcomplex _ (isEquivalenceEdge_of_edge_eq rfl (hK x)), ?_, ?_⟩
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hza m)
      ⟨i.app m y, Or.inl ⟨y, rfl⟩⟩).trans ((ha'R _ ⟨y, rfl⟩).trans ?_)
    exact congrArg (fun w => ι.app m (a.app m w)) (hinv y)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hKH m)
      (((⟨i.app m y.1, Or.inl ⟨y.1, rfl⟩⟩ : (T : SSet.{u}).obj m), y.2) :
        ((T : SSet.{u}) ⊗ Δ[1]).obj m)).trans ((hkR _ _ ⟨y.1, rfl⟩).trans ?_)
    exact congrArg (fun w => ι'.app m (H.h.app m (w, y.2))) (hinv y.1)

/-- A categorical equivalence of quasicategories restricts to one between full parts if every
vertex of the part downstairs is equivalent to the image of one of the part upstairs. -/
theorem isCategoricalEquivalence_fullPartMap (hf : IsCategoricalEquivalence_o f)
    (hPQ : ∀ a, P a → Q (f.app _ a))
    (hs : ∀ q, Q q → ∃ (a : X _⦋0⦌) (e : Edge (f.app _ a) q), P a ∧ IsEquivalenceEdge_o e) :
    IsCategoricalEquivalence_o (fullPartMap f hPQ) :=
  have := quasicategory_fullSubcomplex (X := X) P
  have := quasicategory_fullSubcomplex (X := Y) Q
  isCategoricalEquivalence_of_hasHomotopyLifts
    (hasHomotopyLifts_fullPartMap hf.hasHomotopyLifts hPQ hs)

end SSet
