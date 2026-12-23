import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.Bridge.Proofs.InfinityCat.Directions.Evaluation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy

/-!
# Restriction of functors over the base lifts invertible homotopies

For a diagram `G` of quasicategories, restriction of the functors over the base into the relative
nerve of `G` along an injective map of diagrams lifts invertible homotopies: the homotopy is a
cylinder over a constant one of the base, extended from the union of the two given pieces.

## Main results

* `Canon.RelativeNerve.liftsInvertibleHomotopies_precomp`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {S S' B : SSet.{u}} {F : S ⟶ S'}

/-- The degenerate simplices at the vertices outside a subcomplex. -/
def verticesOutside (A : B.Subcomplex) : B.Subcomplex where
  obj m := {x | ∃ v : B _⦋0⦌, v ∉ A.obj _ ∧ B.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v = x}
  map {m m'} a := by
    rintro x ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [← Functor.map_comp_apply]
    exact congrArg (fun g : op ⦋0⦌ ⟶ m' ↦ B.map g v)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- Pointwise invertible homotopies lift along an inner fibration of quasicategories over
homotopies which are constant. -/
theorem exists_cylinder_lift_constant [InnerFibration F] [Quasicategory S'] (A : B.Subcomplex)
    (f₀ : B ⟶ S) (h : Δ[1] ⊗ (A : SSet.{u}) ⟶ S) (hh : IsPointwiseInvertible h)
    (h₀ : atTime 0 (A : SSet.{u}) ≫ h = A.ι ≫ f₀)
    (w : h ≫ F = snd _ _ ≫ A.ι ≫ f₀ ≫ F) :
    ∃ H : Δ[1] ⊗ B ⟶ S, atTime 0 B ≫ H = f₀ ∧ (Δ[1] : SSet.{u}) ◁ A.ι ≫ H = h ∧
      H ≫ F = snd _ _ ≫ f₀ ≫ F ∧ IsPointwiseInvertible H := by
  have disjoint : ∀ {m} (x : B.obj m), x ∈ A.obj m → x ∈ (verticesOutside A).obj m → False := by
    rintro m x hx ⟨v, hv, rfl⟩
    refine hv ?_
    have := A.map (SimplexCategory.const ⦋0⦌ m.unop 0).op hx
    change B.map _ (B.map _ v) ∈ A.obj _ at this
    rw [← Functor.map_comp_apply, show (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫
      (SimplexCategory.const ⦋0⦌ m.unop 0).op = 𝟙 (op ⦋0⦌) from
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)] at this
    rwa [B.map_id_apply] at this
  obtain ⟨k, hkA, hkV⟩ := exists_cylinder_desc A (verticesOutside A) h
    (snd _ _ ≫ (verticesOutside A).ι ≫ f₀) fun t x hx hx' ↦ (disjoint x hx hx').elim
  have hk : IsPointwiseInvertible k := by
    rintro ⟨x, hA | hV⟩
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hkA _ _ (A.map _ hA)).symm
        (hh ⟨x, hA⟩)
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_σ (f₀.app _ x))
      exact (NatTrans.naturality_apply f₀ _ x).symm.trans
        (hkV _ _ ((verticesOutside A).map _ hV)).symm
  have hk₀ : atTime 0 _ ≫ k = (A ⊔ verticesOutside A).ι ≫ f₀ := by
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨x, hx⟩
    rcases hx with hA | hV
    · exact (hkA _ x hA).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) ⟨x, hA⟩)
    · exact hkV _ x hV
  have hkF : k ≫ F = (Δ[1] : SSet.{u}) ◁ (A ⊔ verticesOutside A).ι ≫ snd _ _ ≫ f₀ ≫ F := by
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨t, x, hx⟩
    rcases hx with hA | hV
    · exact (congrArg (F.app m) (hkA t x hA)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app w m)
          ((t, ⟨x, hA⟩) : ((Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})).obj m))
    · exact congrArg (F.app m) (hkV t x hV)
  have hA' : ∀ b : B _⦋0⦌, b ∉ (A ⊔ verticesOutside A).obj _ →
      HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (invertibleArrowsOver F) :=
    fun b hb ↦ absurd (Or.inr ⟨b, fun h ↦ hb (Or.inl h), (congrArg (fun g ↦ B.map g b)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _) :
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _)).trans (B.map_id_apply _ b)⟩) hb
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ := exists_cylinder_lift hasEquivalenceHornLifts
    (A ⊔ verticesOutside A) hA' f₀ k hk hk₀ (snd _ _ ≫ f₀ ≫ F)
    (by rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]) hkF
  refine ⟨H, h₁, ?_, h₃, h₄⟩
  refine SSet.hom_ext fun m ↦ ?_
  ext ⟨t, x, hx⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m)
    ((t, ⟨x, Or.inl hx⟩) : ((Δ[1] : SSet.{u}) ⊗ ((A ⊔ verticesOutside A : B.Subcomplex) :
      SSet.{u})).obj m)).trans (hkA t x hx)

end SSet

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {F F' G : I ⥤ SSet.{u}} {B C : SSet.{u}}

/-- The value of functors at a vertex of the relative nerve. -/
noncomputable def evalVertexAt (s : (relativeNerve F) _⦋0⦌) : functorSpace F G ⟶ relativeNerve G :=
  lift (SSet.const s) (𝟙 _) ≫ familyHom (𝟙 _)

/-- The end of a pointwise invertible homotopy over a constant one carries an edge to a
coCartesian one if its start does. -/
theorem isCocartesianEdge_atTime_one (hG : ∀ c, SSet.Quasicategory (G.obj c))
    {H : Δ[1] ⊗ C ⟶ relativeNerve G} {f₀ : C ⟶ relativeNerve G}
    (hHb : H ≫ toBase G = snd _ _ ≫ f₀ ≫ toBase G) (hH : SSet.IsPointwiseInvertible H)
    (e : C _⦋1⦌) (he : IsCocartesianEdge ((SSet.atTime 0 C ≫ H).app _ e)) :
    IsCocartesianEdge ((SSet.atTime 1 C ≫ H).app _ e) := by
  have hv : ∀ c : C _⦋0⦌, IsCocartesianEdge (SSet.cylinderEdge H c) := fun c ↦ by
    refine (isEquivalenceEdge_iff_isCocartesianEdge
      (c := (show Simplex G 0 from f₀.app _ c).base.obj 0) _ ?_).1 (hH c)
    have hb := (toBase_eq_iff _ _).1 (ConcreteCategory.congr_hom (NatTrans.congr_app hHb _)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 _), C.σ 0 c) :
        ((Δ[1] : SSet.{u}) ⊗ C).obj (op ⦋1⦌)))
    refine hb.trans ((congrArg Simplex.base (NatTrans.naturality_apply f₀ _ c)).trans ?_)
    exact comp_eq_const (show Simplex G 0 from f₀.app _ c).base _
  let x : Fin 2 → ((Δ[1] : SSet.{u}) ⊗ C) _⦋2⦌ := fun j ↦
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ j), C.σ j.rev e)
  have face : ∀ (j : Fin 2) (i : Fin 3), (relativeNerve G).δ i (H.app _ (x j)) = H.app _
      ((Δ[1] : SSet.{u}).δ i (x j).1, C.δ i (x j).2) := fun j i ↦
    (NatTrans.naturality_apply H _ _).symm
  have hdiag : IsCocartesianEdge ((relativeNerve G).δ 1 (H.app _ (x 0))) := by
    refine (isCocartesianEdge_triangle_left (H.app _ (x 0)) ?_).1 ?_
    · rw [face]
      refine Eq.mp (congrArg IsCocartesianEdge ?_) he
      refine congrArg (H.app _) (Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) ?_)
      · ext i; fin_cases i <;> rfl
      · exact (C.δ_comp_σ_succ_apply (i := 1) e).symm
    · rw [face]
      refine Eq.mp (congrArg IsCocartesianEdge ?_) (hv (C.δ 0 e))
      refine congrArg (H.app _) (Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) ?_)
      · ext i; fin_cases i <;> rfl
      · exact (C.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e).symm
  have hdiag' : IsCocartesianEdge ((relativeNerve G).δ 1 (H.app _ (x 1))) := by
    rw [face] at hdiag ⊢
    refine Eq.mp (congrArg IsCocartesianEdge ?_) hdiag
    refine congrArg (H.app _) (Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) ?_)
    · ext i; fin_cases i <;> rfl
    · exact (C.δ_comp_σ_self_apply (i := 1) e).trans (C.δ_comp_σ_succ_apply (i := 0) e).symm
  have h := (isCocartesianEdge_triangle_left (H.app _ (x 1)) ?_).2 hdiag'
  · rw [face] at h
    refine Eq.mp (congrArg IsCocartesianEdge ?_) h
    refine congrArg (H.app _) (Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) ?_)
    · ext i; fin_cases i <;> rfl
    · exact C.δ_comp_σ_self_apply (i := 0) e
  · rw [face]
    refine Eq.mp (congrArg IsCocartesianEdge ?_) (hv (C.δ 1 e))
    refine congrArg (H.app _) (Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) ?_)
    · ext i; fin_cases i <;> rfl
    · exact (C.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).symm

/-- The exchange of the factors of a cylinder on a product. -/
abbrev toCylinder (X B : SSet.{u}) : X ⊗ (B ⊗ Δ[1]) ⟶ Δ[1] ⊗ (X ⊗ B) :=
  lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _))

/-- The inverse exchange. -/
abbrev ofCylinder (X B : SSet.{u}) : Δ[1] ⊗ (X ⊗ B) ⟶ X ⊗ (B ⊗ Δ[1]) :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))

/-- Restriction along an injective map of diagrams lifts invertible homotopies. -/
theorem liftsInvertibleHomotopies_precomp (hG : ∀ c, SSet.Quasicategory (G.obj c)) (α : F' ⟶ F)
    (hα : ∀ c m, Function.Injective ((α.app c).app m)) :
    SSet.LiftsInvertibleHomotopies (precomp α : functorSpace F G ⟶ functorSpace F' G) := by
  intro A B i _ z w L hL hLA
  have := innerFibration_toBase G hG
  have := quasicategory_points.{u} (I := I)
  have := quasicategory_relativeNerve G hG
  have hmapNat : ∀ m, Function.Injective ((mapNat α).app m) := by
    rintro m ⟨b, f, hf⟩ ⟨b', f', hf'⟩ h
    obtain rfl : b = b' := congrArg Simplex.base h
    refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ hα _ _ ?_))
    exact eq_of_heq (congr_arg_heq (fun s : Simplex F _ ↦ s.fibre j) h)
  have hinj : ∀ m, Function.Injective ((mapNat α ▷ B).app m) := fun m x y h ↦
    Prod.ext (hmapNat m (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  have : Mono (mapNat α ▷ B) := by
    have : ∀ m, Mono ((mapNat α ▷ B).app m) := fun m ↦ (mono_iff_injective _).2 (hinj m)
    exact NatTrans.mono_of_mono_app _
  let P : (relativeNerve F ⊗ B).Subcomplex := SSet.Subcomplex.range (mapNat α ▷ B)
  let Q : (relativeNerve F ⊗ B).Subcomplex :=
    (SSet.Subcomplex.range i).preimage (snd _ _)
  let e : relativeNerve F' ⊗ B ⟶ (P : SSet.{u}) := Subfunctor.toRange (mapNat α ▷ B)
  have he : ∀ {m} (x : (relativeNerve F ⊗ B).obj m) (hx : x ∈ P.obj m),
      (mapNat α ▷ B).app m ((inv e).app m ⟨x, hx⟩) = x := fun {m} x hx ↦ by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e) m) ⟨x, hx⟩
    exact congrArg Subtype.val this
  let f₁ : Δ[1] ⊗ (P : SSet.{u}) ⟶ relativeNerve G :=
    (Δ[1] : SSet.{u}) ◁ inv e ≫ ofCylinder _ _ ≫ familyHom L.h
  let f₂ : Δ[1] ⊗ (Q : SSet.{u}) ⟶ relativeNerve G := snd _ _ ≫ Q.ι ≫ familyHom z
  have hf₁ : ∀ {m} (t : (Δ[1] : SSet.{u}).obj m) (x : (relativeNerve F ⊗ B).obj m)
      (hx : x ∈ P.obj m) (y : (relativeNerve F' ⊗ B).obj m), (mapNat α ▷ B).app m y = x →
      f₁.app m (t, ⟨x, hx⟩) = (familyHom L.h).app m (y.1, (y.2, t)) := fun {m} t x hx y hy ↦ by
    obtain rfl : (inv e).app m ⟨x, hx⟩ = y := hinj m ((he x hx).trans hy.symm)
    rfl
  obtain ⟨h, hP, hQ⟩ := SSet.exists_cylinder_desc P Q f₁ f₂ fun {m} t x hxP hxQ ↦ by
    obtain ⟨a, ha⟩ := hxQ
    obtain ⟨⟨s, b⟩, rfl⟩ := hxP
    refine (hf₁ t _ _ (s, b) rfl).trans ?_
    change i.app m a = b at ha
    subst ha
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg familyHom hLA) m)
      ((s, (a, t)) : (relativeNerve F' ⊗ (A ⊗ Δ[1])).obj m)
    rw [familyHom_comp, familyHom_comp, familyHom_comp, familyHom_comp_precomp] at h
    exact h
  have hbase : ∀ {m} (t : (Δ[1] : SSet.{u}).obj m) (x : (relativeNerve F ⊗ B).obj m)
      (hx : x ∈ (P ⊔ Q).obj m), (h.app m (t, ⟨x, hx⟩)).base = x.1.base := by
    rintro m t x (hx | hx)
    · rw [hP t x hx]
      refine (base_familyHom L.h m _).trans ?_
      exact congrArg (fun y : (relativeNerve F ⊗ B).obj m ↦ y.1.base) (he x hx)
    · rw [hQ t x hx]
      exact base_familyHom z m x
  have hh : SSet.IsPointwiseInvertible h := by
    rintro ⟨x, hx | hx⟩
    · obtain ⟨⟨s, b⟩, hy⟩ := hx
      have hh₁ : SSet.cylinderEdge h ⟨x, Or.inl ⟨(s, b), hy⟩⟩ =
          (edgeCylinder (L.track b).edge).app _
            (SSet.stdSimplex.objEquiv.symm (𝟙 _), (relativeNerve F').σ 0 s) := by
        subst hy
        refine (hP _ _ (P.map _ ⟨(s, b), rfl⟩)).trans ?_
        refine (hf₁ _ _ _ ((relativeNerve F' ⊗ B).σ 0 (s, b))
          (NatTrans.naturality_apply (mapNat α ▷ B) _ _)).trans ?_
        refine congrArg (fun t ↦ ((L.h.app _) t).hom.app _ _) (Prod.ext ?_ ?_)
        · exact (SSet.Edge.id_edge b).symm
        · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) hh₁.symm ?_
      have := quasicategory_functorSpace (F := F') hG
      have ht := hL b
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
        (SSet.isEquivalenceEdge_mk'_app
          (SSet.isEquivalenceEdge_of_edge_eq (e := L.track b) rfl ht :
            SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (L.track b).edge))
          (evalVertexAt (G := G) s))
      refine congrArg (fun r ↦ (L.track b).edge.hom.app _ (r, idSimplex (op ⦋1⦌))) ?_
      exact congrArg (fun g ↦ (relativeNerve F').map g s) (Quiver.Hom.unop_inj
        (SimplexCategory.isTerminalZero.hom_ext _ _))
    · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
        (SSet.isEquivalenceEdge_σ ((familyHom z).app _ x))
      exact ((hQ _ _ (Q.map _ hx)).trans (NatTrans.naturality_apply (familyHom z) _ x)).symm
  have h₀ : SSet.atTime 0 _ ≫ h = (P ⊔ Q).ι ≫ familyHom z := by
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨x, hx⟩
    rcases hx with hx | hx
    · refine (hP _ x hx).trans ?_
      obtain ⟨y, rfl⟩ := hx
      refine (hf₁ _ _ _ y rfl).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg familyHom L.h₀) m) y
    · exact hQ _ x hx
  obtain ⟨H, hH₀, hHh, hHb, hH⟩ := SSet.exists_cylinder_lift_constant (F := toBase G) (P ⊔ Q)
    (familyHom z) h hh h₀ (by
      refine SSet.hom_ext fun m ↦ ?_
      ext ⟨t, x, hx⟩
      exact (toBase_eq_iff _ _).2 ((hbase t x hx).trans (base_familyHom z m x).symm))
  have hHb' : (toCylinder _ _ ≫ H) ≫ toBase G = fst _ _ ≫ toBase F := by
    rw [Category.assoc, hHb, CartesianMonoidalCategory.lift_snd_assoc, familyHom_toBase,
      CartesianMonoidalCategory.lift_fst_assoc]
  obtain ⟨f, hf⟩ := exists_ofFamily (toCylinder _ _ ≫ H) hHb' fun v a ha ↦ by
    obtain ⟨b, t⟩ := v
    have key : ∀ j : Fin 2, IsCocartesianEdge
        ((SSet.atTime j _ ≫ H).app _ (a, B.σ 0 b)) := by
      have h0 : IsCocartesianEdge ((SSet.atTime 0 _ ≫ H).app _ (a, B.σ 0 b)) := by
        rw [hH₀]
        exact cocartesian_familyHom z b ha
      intro j
      fin_cases j
      · exact h0
      · exact isCocartesianEdge_atTime_one hG hHb hH _ h0
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    refine Eq.mp (congrArg IsCocartesianEdge ?_) (key j)
    exact congrArg (H.app _) (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext; rfl)) rfl)
  have hz₀ : SSet.ι₀ ≫ f = z := familyHom_injective (by
    rw [familyHom_comp, hf]
    refine Eq.trans ?_ hH₀
    rfl)
  let M : SSet.Homotopy z (SSet.ι₁ ≫ f) := SSet.Homotopy.ofCylinder f hz₀ rfl
  have hQf : i ▷ Δ[1] ≫ f = fst _ _ ≫ i ≫ z := familyHom_injective (by
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨s, a, t⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hf m)
      ((s, (i.app m a, t)) : (relativeNerve F ⊗ (B ⊗ Δ[1])).obj m)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hHh m)
      ((t, ⟨(s, i.app m a), Or.inr ⟨a, rfl⟩⟩) :
        ((Δ[1] : SSet.{u}) ⊗
          ((P ⊔ Q : (relativeNerve F ⊗ B).Subcomplex) : SSet.{u})).obj m)).trans ?_
    exact hQ t _ ⟨a, rfl⟩)
  refine ⟨SSet.ι₁ ≫ f, M, fun b ↦ ?_, ?_, hQf⟩
  · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl
      (isEquivalenceEdge_functorSpace hG _ fun k ↦ ?_)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (hH (k, b))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋1⦌))
      (((relativeNerve F).σ 0 k, ((SSet.Edge.id b).edge, SSet.stdSimplex.objMk₁ 1)) :
        (relativeNerve F ⊗ (B ⊗ Δ[1])).obj (op ⦋1⦌))).symm
    exact congrArg (H.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl)
      (Prod.ext rfl (SSet.Edge.id_edge b).symm))
  · refine familyHom_injective (?_ : familyHom (f ≫ precomp α) = familyHom L.h)
    rw [familyHom_comp_precomp, hf]
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨s, b, t⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hHh m)
      ((t, ⟨((mapNat α).app m s, b), Or.inl ⟨(s, b), rfl⟩⟩) :
        ((Δ[1] : SSet.{u}) ⊗ ((P ⊔ Q : (relativeNerve F ⊗ B).Subcomplex) : SSet.{u})).obj
          m)).trans ((hP t _ ⟨(s, b), rfl⟩).trans ?_)
    exact hf₁ t _ _ (s, b) rfl

end Canon.RelativeNerve
