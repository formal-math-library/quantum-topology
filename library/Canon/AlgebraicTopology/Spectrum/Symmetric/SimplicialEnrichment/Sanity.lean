import Canon.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Logic.Equiv.Fin.Basic
import Canon.Models.SimplicialPowerFunctor

section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite PointedSSet

namespace SimplicialEnrichment.Sanity

/-- The one-point pointed simplicial set `∗`. -/
abbrev pt : PointedSSet.{u} := Under.mk (𝟙 (𝟙_ SSet.{u}))

/-- The identity S∗-functor. -/
def idSFunctor : PointedSimplicialFunctor.{u} where
  toFunctor := 𝟭 _
  map _ _ := 𝟙 _
  map_zero _ _ h := h
  map_id _ h := h
  map_comp _ _ _ h := h

/-- The identity functor of `S∗`, with `h` the identity, is an S∗-functor. -/
theorem exists_pointedSimplicialFunctor_id :
    ∃ R : PointedSimplicialFunctor.{u}, R.toFunctor = 𝟭 _ :=
  ⟨{ toFunctor := 𝟭 _, map := fun _ _ => 𝟙 _, map_zero := fun _ _ h => h,
     map_id := fun _ h => h, map_comp := fun _ _ _ h => h }, rfl⟩

/-- Every S∗-functor sends the one-point simplicial set to a one-point simplicial set (it is
pointed and preserves identities: the identity of `∗` is its constant map). -/
theorem PointedSimplicialFunctor.subsingleton_obj_pt (R : PointedSimplicialFunctor.{u})
    (k : SimplexCategory) : Subsingleton ((R.toFunctor.obj pt).right.obj (op k)) := by
  let x : (𝟙_ SSet.{u}).obj (op ⦋0⦌) := (toUnit Δ[0]).app _ (SSet.yonedaEquiv (𝟙 Δ[0]))
  have hi : simplexHom ((PointedSSet.mappingSpace pt pt).hom.app _ x) = fst _ _ :=
    toUnit_unique _ _
  have hw := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ (PointedSSet.mappingSpace (R.toFunctor.obj pt)
    (R.toFunctor.obj pt)).right => simplexHom (φ.app (op ⦋0⦌) x)) (Under.w (R.map pt pt))
  have hfst : (fst _ _ : (R.toFunctor.obj pt).right ⊗ Δ[0] ⟶ _) =
      toUnit _ ≫ (R.toFunctor.obj pt).hom := (R.map_id _ hi).symm.trans hw
  have key : ∀ c : (R.toFunctor.obj pt).right.obj (op k),
      SSet.yonedaEquiv.symm c = toUnit _ ≫ (R.toFunctor.obj pt).hom := fun c => by
    simpa only [lift_fst, comp_toUnit_assoc] using
      lift (SSet.yonedaEquiv.symm c) (SSet.stdSimplex.isTerminalObj₀.from _) ≫= hfst
  exact ⟨fun a b => SSet.yonedaEquiv.symm.injective ((key a).trans (key b).symm)⟩

/-- Degenerate case: the identity transformation of an S∗-functor is S∗-natural. -/
theorem PointedSimplicialNatTrans.exists_id (R : PointedSimplicialFunctor.{u}) :
    ∃ τ : PointedSimplicialNatTrans R R, τ.app = 𝟙 _ :=
  ⟨⟨𝟙 _, fun _ => by simp only [NatTrans.id_app, Under.id_right, Category.comp_id,
    id_whiskerRight, Category.id_comp]⟩, rfl⟩

/-- `e.hom.right ≫ e.inv.right = 𝟙` for an isomorphism of pointed simplicial sets. -/
@[reassoc]
lemma hom_right_inv_right {A B : PointedSSet.{u}} (e : A ≅ B) :
    e.hom.right ≫ e.inv.right = 𝟙 _ := by
  rw [← Under.comp_right, e.hom_inv_id, Under.id_right]

/-- `e.inv.right ≫ e.hom.right = 𝟙` for an isomorphism of pointed simplicial sets. -/
@[reassoc]
lemma inv_right_hom_right {A B : PointedSSet.{u}} (e : A ≅ B) :
    e.inv.right ≫ e.hom.right = 𝟙 _ := by
  rw [← Under.comp_right, e.inv_hom_id, Under.id_right]

/-- The naturality square of `τ` on underlying simplicial sets. -/
lemma natTrans_right {F G : PointedSSet.{u} ⥤ PointedSSet.{u}} (τ : F ⟶ G) {A B : PointedSSet.{u}}
    (g : A ⟶ B) : (F.map g).right ≫ (τ.app B).right = (τ.app A).right ≫ (G.map g).right := by
  rw [← Under.comp_right, τ.naturality, Under.comp_right]

/-- Conjugating an equivariance square by isomorphisms. -/
lemma conj_act {C : Type*} [Category C] {a b c d : C} {A : a ⟶ a} {h : a ⟶ b} {RG : b ⟶ b}
    {t : b ⟶ c} {R'G : c ⟶ c} {i' : c ⟶ d} {h' : d ⟶ c} {A' : d ⟶ d}
    (hA : A ≫ h = h ≫ RG) (hn : RG ≫ t = t ≫ R'G) (hA' : A' ≫ h' = h' ≫ R'G)
    (hi : h' ≫ i' = 𝟙 _) (hi' : i' ≫ h' = 𝟙 _) :
    A ≫ h ≫ t ≫ i' = (h ≫ t ≫ i') ≫ A' := by
  have e : R'G ≫ i' = i' ≫ A' := by
    calc R'G ≫ i' = i' ≫ h' ≫ R'G ≫ i' := by rw [reassoc_of% hi']
    _ = i' ≫ A' ≫ h' ≫ i' := by rw [reassoc_of% hA']
    _ = i' ≫ A' := by rw [hi, Category.comp_id]
  simp only [Category.assoc]
  rw [reassoc_of% hA, reassoc_of% hn, e]

/-- Conjugating a structure-map square by isomorphisms. -/
lemma conj_σ {C : Type*} [Category C] [MonoidalCategory C] {W a a1 b b1 c c1 d d1 : C}
    {S : a ⊗ W ⟶ a1} {h0 : a ⟶ b} {h1 : a1 ⟶ b1} {SR : b ⊗ W ⟶ b1} {t0 : b ⟶ c}
    {t1 : b1 ⟶ c1} {SR' : c ⊗ W ⟶ c1} {S' : d ⊗ W ⟶ d1} {k0 : d ⟶ c} {k1 : d1 ⟶ c1}
    {i0 : c ⟶ d} {i1 : c1 ⟶ d1}
    (hS : S ≫ h1 = h0 ▷ W ≫ SR) (hn : SR ≫ t1 = t0 ▷ W ≫ SR')
    (hS' : S' ≫ k1 = k0 ▷ W ≫ SR') (hk1 : k1 ≫ i1 = 𝟙 _) (hi0 : i0 ≫ k0 = 𝟙 _) :
    S ≫ h1 ≫ t1 ≫ i1 = (h0 ≫ t0 ≫ i0) ▷ W ≫ S' := by
  have e : SR' ≫ i1 = i0 ▷ W ≫ S' := by
    calc SR' ≫ i1 = (i0 ≫ k0) ▷ W ≫ SR' ≫ i1 := by
          rw [hi0, MonoidalCategory.id_whiskerRight, Category.id_comp]
    _ = i0 ▷ W ≫ S' ≫ k1 ≫ i1 := by
          rw [reassoc_of% hS', MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = i0 ▷ W ≫ S' := by rw [hk1, Category.comp_id]
  rw [reassoc_of% hS, reassoc_of% hn, e]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The map `RX → R'X` of prolongations induced by an S∗-natural `τ : R → R'`, with
components `(RX)ₙ ≅ R(Xₙ) → R'(Xₙ) ≅ (R'X)ₙ`. -/
def prolongationHom {R R' : PointedSimplicialFunctor.{u}} (τ : PointedSimplicialNatTrans R R')
    {X : SSet.SymmetricSpectrum.{u}} (P : R.Prolongation X) (P' : R'.Prolongation X) :
    P.spectrum ⟶ P'.spectrum :=
  { app := fun n => (P.iso n).hom.right ≫ (τ.app.app (X.level n)).right ≫ (P'.iso n).inv.right
    base := fun n => ((reassoc_of% (Under.w (P.iso n).hom)) _).trans
      (((reassoc_of% (Under.w (τ.app.app (X.level n)))) _).trans (Under.w (P'.iso n).inv))
    act := fun n γ => conj_act (P.act n γ) (natTrans_right τ.app _) (P'.act n γ)
      (hom_right_inv_right _) (inv_right_hom_right _)
    σ := fun n => conj_σ (P.σ n) (τ.map_app (X.structureSimplex n)) (P'.σ n)
      (hom_right_inv_right _) (inv_right_hom_right _) }

/-- Characterisation (prolongation of `τ`): an S∗-natural transformation `τ : R → R'` prolongs to a
map of symmetric spectra `RX → R'X` with components `(RX)ₙ ≅ R(Xₙ) → R'(Xₙ) ≅ (R'X)ₙ`; this uses
S∗-naturality on the `1`-simplices `σₙ`, not only plain naturality. -/
theorem PointedSimplicialNatTrans.exists_prolongation_hom {R R' : PointedSimplicialFunctor.{u}}
    (τ : PointedSimplicialNatTrans R R') {X : SSet.SymmetricSpectrum.{u}} (P : R.Prolongation X)
    (P' : R'.Prolongation X) :
    ∃ φ : P.spectrum ⟶ P'.spectrum, ∀ n, SSet.SymmetricSpectrum.Hom.app φ n =
      (P.iso n).hom.right ≫ (τ.app.app (X.level n)).right ≫ (P'.iso n).inv.right :=
  ⟨prolongationHom τ P P', fun _ => rfl⟩

/-- The identity S∗-natural transformation. -/
def idSNatTrans (R : PointedSimplicialFunctor.{u}) : PointedSimplicialNatTrans R R :=
  ⟨𝟙 _, fun _ => by simp only [NatTrans.id_app, Under.id_right, Category.comp_id, id_whiskerRight,
    Category.id_comp]⟩

/-- Characterisation (uniqueness of `RX`): two prolongations of `X` along `R` have isomorphic
spectra, through an isomorphism compatible with their level isomorphisms `(RX)ₙ ≅ R(Xₙ)`. -/
theorem Prolongation.exists_iso {R : PointedSimplicialFunctor.{u}} {X : SSet.SymmetricSpectrum.{u}}
    (P Q : R.Prolongation X) :
    ∃ e : P.spectrum ≅ Q.spectrum, ∀ n,
      SSet.SymmetricSpectrum.Hom.app e.hom n = (P.iso n).hom.right ≫ (Q.iso n).inv.right := by
  refine ⟨⟨prolongationHom (idSNatTrans R) P Q, prolongationHom (idSNatTrans R) Q P, ?_, ?_⟩,
    fun n => ?_⟩
  · refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    change ((P.iso n).hom.right ≫ ((idSNatTrans R).app.app (X.level n)).right ≫
      (Q.iso n).inv.right) ≫ (Q.iso n).hom.right ≫ ((idSNatTrans R).app.app (X.level n)).right ≫
        (P.iso n).inv.right = 𝟙 _
    simp only [Under.mk_right, idSNatTrans, NatTrans.id_app, Under.id_right, Category.id_comp,
        Category.assoc, Under.inv_right_hom_right_assoc, Under.hom_right_inv_right]
  · refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    change ((Q.iso n).hom.right ≫ ((idSNatTrans R).app.app (X.level n)).right ≫
      (P.iso n).inv.right) ≫ (P.iso n).hom.right ≫ ((idSNatTrans R).app.app (X.level n)).right ≫
        (Q.iso n).inv.right = 𝟙 _
    simp only [Under.mk_right, idSNatTrans, NatTrans.id_app, Under.id_right, Category.id_comp,
        Category.assoc, Under.inv_right_hom_right_assoc, Under.hom_right_inv_right]
  · change (P.iso n).hom.right ≫ ((idSNatTrans R).app.app (X.level n)).right ≫
      (Q.iso n).inv.right = _
    simp only [Under.mk_right, idSNatTrans, NatTrans.id_app, Under.id_right, Category.id_comp]

/-- Existence: a symmetric spectrum is a prolongation of itself along the identity
S∗-functor. -/
theorem exists_prolongation_id (X : SSet.SymmetricSpectrum.{u}) :
    ∃ P : idSFunctor.Prolongation X, P.spectrum = X :=
  ⟨{ spectrum := X
     iso := fun n => Iso.refl (X.level n)
     act := fun n γ => by simp only [idSFunctor, Functor.id_obj, Under.mk_right, Iso.refl_hom,
       Under.id_right, Category.comp_id, Functor.id_map, Under.homMk_right, Category.id_comp]
     σ := fun n => by
       show X.σ n ≫ 𝟙 _ = (𝟙 (X.X n) ▷ Δ[1]) ≫ X.σ n
       simp only [Category.comp_id, id_whiskerRight, Category.id_comp] }, rfl⟩

/-- Characterisation: the level isomorphisms of any prolongation along the identity S∗-functor
form a map of symmetric spectra to `X` (they respect the `Σₙ`-actions and structure maps). -/
theorem prolongation_id_hom (X : SSet.SymmetricSpectrum.{u}) (P : idSFunctor.Prolongation X) :
    ∃ f : P.spectrum ⟶ X, ∀ n, SSet.SymmetricSpectrum.Hom.app f n = (P.iso n).hom.right :=
  ⟨SSet.SymmetricSpectrum.Hom.mk (fun n => (P.iso n).hom.right) (fun n => Under.w (P.iso n).hom)
    P.act P.σ, fun _ => rfl⟩

/-- Degenerate case: the power `X^∗` by the one-point simplicial set is levelwise a point
(`Map_{S∗}(∗, Xₙ)` has only the constant map). -/
theorem Power.subsingleton_pt {X : SSet.SymmetricSpectrum.{u}} (P : X.Power pt) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((P.spectrum.X n).obj k) := by
  have h : ∀ e : (PointedSSet.mappingSpaceObj pt (X.level n)).obj k,
      simplexHom e = toUnit _ ≫ X.base n := fun e => by
    have he := e.2
    change (𝟙 (𝟙_ SSet.{u}) ▷ _) ≫ simplexHom e = toUnit _ ≫ X.base n at he
    rwa [id_whiskerRight, Category.id_comp] at he
  let e := ((Under.forget _).mapIso (P.iso n)).app k
  exact ⟨fun a b => e.toEquiv.injective (Subtype.ext ((h _).trans (h _).symm))⟩

/-- The map `X^K → X^K` between two powers, `(X^K)ₙ ≅ Map_{S∗}(K, Xₙ) ≅ (X^K)ₙ`. -/
def powerHom {X : SSet.SymmetricSpectrum.{u}} {K : PointedSSet.{u}} (P Q : X.Power K) :
    P.spectrum ⟶ Q.spectrum where
  app n := (P.iso n).hom.right ≫ (Q.iso n).inv.right
  base n := ((reassoc_of% (Under.w (P.iso n).hom)) _).trans (Under.w (Q.iso n).inv)
  act n γ := by
    ext k f
    have hQ : ∀ g, (Q.iso n).hom.right.app k ((Q.iso n).inv.right.app k g) = g := fun g =>
      (((Under.forget _).mapIso (Q.iso n)).app k).toEquiv.apply_symm_apply g
    have inj : Function.Injective ((Q.iso n).hom.right.app k) :=
      (((Under.forget _).mapIso (Q.iso n)).app k).toEquiv.injective
    apply inj
    change (Q.iso n).hom.right.app k ((Q.iso n).inv.right.app k ((P.iso n).hom.right.app k
        ((P.spectrum.act n γ).hom.app k f))) = (Q.iso n).hom.right.app k
      ((Q.spectrum.act n γ).hom.app k ((Q.iso n).inv.right.app k ((P.iso n).hom.right.app k f)))
    rw [hQ]
    refine Subtype.ext ((P.act n γ k f).trans ?_)
    refine Eq.trans ?_ (Q.act n γ k _).symm
    rw [hQ]
  σ n := by
    ext k ⟨f, t⟩
    have hQ : ∀ g, (Q.iso (n + 1)).hom.right.app k ((Q.iso (n + 1)).inv.right.app k g) = g :=
      fun g => (((Under.forget _).mapIso (Q.iso (n + 1))).app k).toEquiv.apply_symm_apply g
    have hQ0 : ∀ g, (Q.iso n).hom.right.app k ((Q.iso n).inv.right.app k g) = g := fun g =>
      (((Under.forget _).mapIso (Q.iso n)).app k).toEquiv.apply_symm_apply g
    have inj : Function.Injective ((Q.iso (n + 1)).hom.right.app k) :=
      (((Under.forget _).mapIso (Q.iso (n + 1))).app k).toEquiv.injective
    apply inj
    change (Q.iso (n + 1)).hom.right.app k ((Q.iso (n + 1)).inv.right.app k
        ((P.iso (n + 1)).hom.right.app k ((P.spectrum.σ n).app k (f, t)))) =
      (Q.iso (n + 1)).hom.right.app k ((Q.spectrum.σ n).app k
        ((Q.iso n).inv.right.app k ((P.iso n).hom.right.app k f), t))
    rw [hQ]
    refine Subtype.ext ((P.σ n k f t).trans ?_)
    refine Eq.trans ?_ (Q.σ n k _ t).symm
    rw [hQ0]

/-- Characterisation (uniqueness of `X^K`): two powers of `X` by `K` have isomorphic spectra,
through an isomorphism compatible with their level isomorphisms `(X^K)ₙ ≅ Map_{S∗}(K, Xₙ)`. -/
theorem Power.exists_iso {X : SSet.SymmetricSpectrum.{u}} {K : PointedSSet.{u}} (P Q : X.Power K) :
    ∃ e : P.spectrum ≅ Q.spectrum, ∀ n,
      SSet.SymmetricSpectrum.Hom.app e.hom n = (P.iso n).hom.right ≫ (Q.iso n).inv.right := by
  refine ⟨⟨powerHom P Q, powerHom Q P, ?_, ?_⟩, fun _ => rfl⟩
  · refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    change ((P.iso n).hom.right ≫ (Q.iso n).inv.right) ≫ (Q.iso n).hom.right ≫
      (P.iso n).inv.right = 𝟙 _
    rw [Category.assoc, inv_right_hom_right_assoc, hom_right_inv_right]
  · refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    change ((Q.iso n).hom.right ≫ (P.iso n).inv.right) ≫ (P.iso n).hom.right ≫
      (Q.iso n).inv.right = 𝟙 _
    rw [Category.assoc, inv_right_hom_right_assoc, hom_right_inv_right]

/-- Non-vacuity: the trivial spectrum `∗` has a power `∗^K` by every pointed simplicial set `K`,
namely `∗` itself (`Map_{S∗}(K, ∗)` has only the constant map in every degree). -/
theorem Power.nonempty_trivial (K : PointedSSet.{u}) :
    Nonempty (SSet.SymmetricSpectrum.trivial.{u}.Power K) :=
  ⟨{ spectrum := SSet.SymmetricSpectrum.trivial
     iso := fun _ =>
       { hom := Under.homMk (PointedSSet.mappingSpace K _).hom (Category.id_comp _)
         inv := Under.homMk (toUnit _) (toUnit_unique _ _)
         hom_inv_id := Under.UnderMorphism.ext (toUnit_unique _ _)
         inv_hom_id := Under.UnderMorphism.ext (by
           ext k x
           exact Subtype.ext (toUnit_unique _ _)) }
     act := fun _ _ _ _ => toUnit_unique _ _
     σ := fun _ _ _ _ => toUnit_unique _ _ }⟩

/-- The `0`-simplices of `Map_{Sp^Σ}(X, Y)` are exactly the maps `X → Y`. -/
theorem mappingSpace_zeroSimplices (X Y : SSet.SymmetricSpectrum.{u}) :
    Nonempty ((SSet.SymmetricSpectrum.mappingSpaceObj X Y).obj (op ⦋0⦌) ≃ (X ⟶ Y)) := by
  have hv : ∀ {Z : SSet.{u}} (f g : Z ⟶ Δ[0]), f = g :=
    fun f g => SSet.stdSimplex.isTerminalObj₀.hom_ext f g
  let v : ∀ Z : SSet.{u}, Z ⟶ Δ[0] := fun Z => SSet.stdSimplex.isTerminalObj₀.from Z
  have nat : ∀ {A B : SSet.{u}} (g : A ⟶ B), g ≫ lift (𝟙 B) (v B) = lift (𝟙 A) (v A) ≫ (g ▷ Δ[0]) :=
    fun g => CartesianMonoidalCategory.hom_ext _ _ (by simp only [comp_lift, Category.comp_id,
      lift_fst, lift_whiskerRight, Category.id_comp]) (hv _ _)
  have sec : ∀ A : SSet.{u}, fst A Δ[0] ≫ lift (𝟙 A) (v A) = 𝟙 _ :=
    fun A => CartesianMonoidalCategory.hom_ext _ _ (by simp only [comp_lift, Category.comp_id,
      lift_fst, Category.id_comp]) (hv _ _)
  refine ⟨{ toFun := fun H => SSet.SymmetricSpectrum.Hom.mk
              (fun n => lift (𝟙 _) (v _) ≫ H.app n) (fun n => ?_) (fun n γ => ?_) (fun n => ?_)
            invFun := fun f => SSet.SymmetricSpectrum.HalfSmashHom.mk
              (fun n => fst _ _ ≫ SSet.SymmetricSpectrum.Hom.app f n) (fun n => ?_) (fun n γ => ?_)
              (fun n => ?_)
            left_inv := fun H => ?_
            right_inv := fun f => ?_ }⟩
  · rw [reassoc_of% (nat (X.base n)), H.base, ← Category.assoc,
      toUnit_unique (lift (𝟙 _) (v _) ≫ toUnit _) (𝟙 _), Category.id_comp]
  · rw [reassoc_of% (nat (X.act n γ).hom), H.act, Category.assoc]
  · have e0 : (lift (𝟙 (X.X n)) (v _) ▷ Δ[1]) ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp only [comp_lift, whiskerRight_fst_assoc,
        lift_fst, Category.comp_id, whiskerRight_snd, lift_fst_snd,
          Category.id_comp]) (by simp only [comp_lift, whiskerRight_fst_assoc, lift_fst,
            Category.comp_id, whiskerRight_snd, lift_fst_snd, Category.id_comp])
    have e : X.σ n ≫ lift (𝟙 _) (v _) = (lift (𝟙 _) (v _) ▷ Δ[1]) ≫
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ (X.σ n ▷ Δ[0]) :=
      CartesianMonoidalCategory.hom_ext _ _
        (by simp only [comp_lift, Category.comp_id, lift_fst, lift_whiskerRight,
          whiskerRight_fst_assoc, lift_snd]; rw [← Category.assoc, e0, Category.id_comp]) (hv _ _)
    rw [comp_whiskerRight, Category.assoc, H.σ, reassoc_of% e]
  · rw [whiskerRight_fst_assoc, SSet.SymmetricSpectrum.Hom.base f n,
      toUnit_unique (fst _ _) (toUnit _)]
  · rw [whiskerRight_fst_assoc, SSet.SymmetricSpectrum.Hom.act f n γ, Category.assoc]
  · have e : (fst (X.X n) Δ[0] ▷ Δ[1]) = lift (fst _ _ ≫ fst _ _) (snd _ _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp only [whiskerRight_fst,
        lift_fst]) (by simp only [whiskerRight_snd, lift_snd])
    rw [comp_whiskerRight, Category.assoc, whiskerRight_fst_assoc, lift_fst_assoc,
      SSet.SymmetricSpectrum.Hom.σ f n, e]
  · refine SSet.SymmetricSpectrum.HalfSmashHom.ext (funext fun n => ?_)
    change fst _ _ ≫ lift (𝟙 _) (v _) ≫ H.app n = H.app n
    rw [← Category.assoc, sec, Category.id_comp]
  · refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    change lift (𝟙 _) (v _) ≫ fst _ _ ≫ SSet.SymmetricSpectrum.Hom.app f n = _
    rw [lift_fst_assoc, Category.id_comp]

/-- Agreement: every homotopy `H : Δ[1]₊ ∧ X → Y` of Schwede's Definition 4.5 is a `1`-simplex of
`Map_{Sp^Σ}(X, Y)` with the same levelwise maps. -/
theorem homotopy_mem_mappingSpace {X Y : SSet.SymmetricSpectrum.{u}} {f g : X ⟶ Y}
    (H : SSet.SymmetricSpectrum.Homotopy f g) :
    ∃ s : (SSet.SymmetricSpectrum.mappingSpaceObj X Y).obj (op ⦋1⦌),
      ∀ n, s.app n = (H.app n).h :=
  ⟨⟨fun n => (H.app n).h, H.base, H.act, H.σ⟩, fun _ => rfl⟩

/-- Degenerate case: `Map_{Sp^Σ}(∗, Y)` has exactly one `k`-simplex for every `k`, the zero map
`∗ ∧ Δ[k]₊ → Y` (a `k`-simplex is a `HalfSmashHom ∗ Δ[k] Y`, killing `∗ × Δ[k]`). -/
theorem mappingSpace_trivial_unique (Y : SSet.SymmetricSpectrum.{u}) (k : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((SSet.SymmetricSpectrum.mappingSpaceObj
      SSet.SymmetricSpectrum.trivial Y).obj k)) := by
  rw [SSet.SymmetricSpectrum.mappingSpaceObj_obj]
  refine ⟨{ default := ⟨fun n => toUnit _ ≫ Y.base n, fun n => ?_, fun n γ => ?_, fun n => ?_⟩
            uniq := fun H => SSet.SymmetricSpectrum.HalfSmashHom.ext (funext fun n => ?_) }⟩
  · simp only [comp_toUnit_assoc]
  · simp only [comp_toUnit_assoc, Category.assoc, Y.act_base]
  · rw [comp_whiskerRight, Category.assoc, Y.σ_base]
    simp only [comp_toUnit_assoc]
  · have h := H.base n
    change 𝟙 _ ≫ H.app n = toUnit _ ≫ Y.base n at h
    rwa [Category.id_comp] at h

/-- Agreement: a map of symmetric spectra is a monomorphism iff every level is injective on every
set of simplices. -/
theorem levelMonomorphisms_iff {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    SSet.SymmetricSpectrum.levelMonomorphisms f ↔
      ∀ n k, Function.Injective ((SSet.SymmetricSpectrum.Hom.app f n).app k) := by
  simp only [SSet.SymmetricSpectrum.levelMonomorphisms, NatTrans.mono_iff_mono_app,
    mono_iff_injective]

/-- Degenerate case: the map `∗ → X` from the trivial spectrum is a monomorphism. -/
theorem levelMonomorphisms_fromTrivial (X : SSet.SymmetricSpectrum.{u}) :
    SSet.SymmetricSpectrum.levelMonomorphisms (SSet.SymmetricSpectrum.fromTrivial X) :=
  fun _ => ⟨fun g h _ => toUnit_unique g h⟩

/-- The zero map `Xₖ → ∗ → Yₙ₊ₖ` raising degree by `n`. -/
def zeroSeq (X Y : SymmetricSpectrum.{u}) (n : ℕ) : SymmetricSpectrum.SeqShiftHom X Y n where
  app k := ContinuousMap.const _ (Y.base (n + k))
  base _ := rfl
  act _ _ _ := (Y.act_base _ _).symm

/-- Degenerate case: the basepoint of `Hom_Σ(X, Y)ₙ`, the constant family at the basepoints, is a
point, and the leftover `Σₙ`-action fixes it. -/
theorem seqShiftHom_zero (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    ∃ f : SymmetricSpectrum.SeqShiftHom X Y n, (∀ k x, f.app k x = Y.base (n + k)) ∧
      ∀ γ, SymmetricSpectrum.SeqShiftHom.permAct X Y n γ f = f :=
  ⟨zeroSeq X Y n, fun _ _ => rfl, fun _ => SymmetricSpectrum.SeqShiftHom.ext (funext fun _ =>
    ContinuousMap.ext fun _ => Y.act_base _ _)⟩

/-- The symmetric-sequence structure of `Hom_Σ(X, Y)` is the leftover `Σₙ`-action: evaluation at
level `0` is `Σₙ`-equivariant, `(γ · f)₀(x) = γ · f₀(x)`, since `γ + 1 = γ` in `Σₙ₊₀`. -/
theorem seqInternalHom_map_app_zero {X Y : SymmetricSpectrum.{u}} {n : ℕ}
    (γ : Equiv.Perm (Fin n)) (f : SymmetricSpectrum.SeqShiftHom X Y n) (x : X.X 0) :
    (((SymmetricSpectrum.seqInternalHom X Y).map
        (show (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩ from γ)).right.hom f).app 0 x =
      Y.act n γ (f.app 0 x) := by
  change Y.act (n + 0) (Equiv.Perm.blockSum n 0 (γ, 1)) (f.app 0 x) = _
  congr 2
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd]
  rfl

/-- Non-instance: a family of based maps `fₖ : Xₖ → Yₙ₊ₖ` that fails `Σₖ`-equivariance for `Σₖ`
acting on the last `k` letters at one point is not a point of `Hom_Σ(X, Y)ₙ`. -/
theorem not_seqShiftHom_of_not_equivariant {X Y : SymmetricSpectrum.{u}} {n : ℕ}
    (f : ∀ k, C(X.X k, Y.X (n + k))) (k : ℕ) (γ : Equiv.Perm (Fin k)) (x : X.X k)
    (h : f k (X.act k γ x) ≠ Y.act (n + k) (Equiv.Perm.blockSum n k (1, γ)) (f k x)) :
    ¬ ∃ g : SymmetricSpectrum.SeqShiftHom X Y n, g.app = f := fun ⟨g, hg⟩ =>
  h (hg ▸ g.act k γ x)

/-- `Hom_Σ(X, Y)ₙ` is a k-space (its topology is k-ified). -/
theorem seqShiftHom_uCompactlyGenerated (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    UCompactlyGeneratedSpace.{u} (SymmetricSpectrum.SeqShiftHom X Y n) :=
  (TopCat.toCompactlyGenerated.{u, u}.obj (@TopCat.of (SymmetricSpectrum.SeqShiftHom X Y n)
    (.induced SymmetricSpectrum.SeqShiftHom.app inferInstance))).is_compactly_generated

/-- The family of components `f ↦ (fₖ)ₖ`, into `∏ₖ C(Xₖ, Yₙ₊ₖ)` with the compact-open topologies,
is continuous on `Hom_Σ(X, Y)ₙ`. -/
theorem seqShiftHom_continuous_app (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    Continuous (SymmetricSpectrum.SeqShiftHom.app : SymmetricSpectrum.SeqShiftHom X Y n → _) :=
  @continuous_from_compactlyGenerated _ _
    (.induced SymmetricSpectrum.SeqShiftHom.app inferInstance) _ _
    (fun _ g => continuous_induced_rng.1 (@ContinuousMap.continuous _ _ _
      (.induced SymmetricSpectrum.SeqShiftHom.app inferInstance) g))

/-- `Hom_S(X, Y)ₙ` is a k-space (its topology is k-ified). -/
theorem shiftHom_uCompactlyGenerated (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    UCompactlyGeneratedSpace.{u} (SymmetricSpectrum.ShiftHom X Y n) :=
  let Z := TopCat.toCompactlyGenerated.{u, u}.obj (@TopCat.of (SymmetricSpectrum.ShiftHom X Y n)
    (.induced SymmetricSpectrum.ShiftHom.toSeqShiftHom inferInstance))
  Z.is_compactly_generated

/-- The inclusion `Hom_S(X, Y)ₙ → Hom_Σ(X, Y)ₙ` is continuous. -/
theorem shiftHom_continuous_val (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    Continuous (fun f : SymmetricSpectrum.ShiftHom X Y n =>
      (f.1 : SymmetricSpectrum.SeqShiftHom X Y n)) :=
  @continuous_from_compactlyGenerated _ _
    (.induced SymmetricSpectrum.ShiftHom.toSeqShiftHom inferInstance) _ _
    (fun _ g => continuous_induced_rng.1 (@ContinuousMap.continuous _ _ _
      (.induced SymmetricSpectrum.ShiftHom.toSeqShiftHom inferInstance) g))

/-- Degenerate case: the zero map is a point of `Hom_S(X, Y)ₙ`, since `σ(∗, t) = ∗`. -/
theorem shiftHom_zero (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    ∃ f : SymmetricSpectrum.ShiftHom X Y n, ∀ k x, f.1.app k x = Y.base (n + k) :=
  ⟨⟨zeroSeq X Y n, fun _ _ _ => (Y.σ_base _ _).symm⟩, fun _ _ => rfl⟩

/-- Transport of a level of `Y` along an equality of indices. -/
def castLevel (Y : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) : C(Y.X a, Y.X b) := by
  subst h; exact ContinuousMap.id _

/-- `castLevel` is the identity up to `HEq`. -/
lemma castLevel_heq (Y : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) (y : Y.X a) :
    HEq (castLevel Y h y) y := by
  subst h; rfl

/-- `castLevel` sends the basepoint of `Yₐ` to the basepoint of `Y_b`. -/
lemma castLevel_base (Y : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) :
    castLevel Y h (Y.base a) = Y.base b := by
  subst h; rfl

/-- `castLevel` commutes with the structure maps, `σ_b(cast y, t) = cast σₐ(y, t)`. -/
lemma castLevel_σ (Y : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) (y : Y.X a) (t) :
    castLevel Y (congrArg (· + 1) h) (Y.σ a y t) = Y.σ b (castLevel Y h y) t := by
  subst h; rfl

/-- `castLevel` intertwines the action of `γ ∈ Σₐ` with that of its transport to `Σ_b`. -/
lemma castLevel_act (Y : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) (γ : Equiv.Perm (Fin a))
    (y : Y.X a) :
    castLevel Y h (Y.act a γ y) = Y.act b ((finCongr h).permCongr γ) (castLevel Y h y) := by
  subst h; rfl

/-- `1 + γ ∈ Σ₀₊ₖ` is `γ ∈ Σₖ` transported along `k = 0 + k`. -/
lemma blockSum_zero_left {k : ℕ} (γ : Equiv.Perm (Fin k)) :
    Equiv.Perm.blockSum 0 k (1, γ) = (finCongr (Nat.zero_add k).symm).permCongr γ := by
  ext i
  refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Equiv.Perm.coe_one, Sum.map_inr, finSumFinEquiv_apply_right,
            Fin.val_natAdd, zero_add, finCongr_symm, finCongr_apply, Fin.cast_natAdd,
              Fin.addNat_zero, Fin.val_cast]

/-- Agreement (HSS p. 67, `Hom_S(X, Y)₀ = C_{Sp^Σ_{T∗}}(X, Y)`): every map `X ⟶ Y` of symmetric
spectra of spaces is a point of `Hom_S(X, Y)₀`, with the same components up to `0 + k = k`. -/
theorem shiftHom_zero_of_hom {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    ∃ g : SymmetricSpectrum.ShiftHom X Y 0, ∀ k x, HEq (g.1.app k x) (f.app k x) := by
  refine ⟨⟨⟨fun k => (castLevel Y (Nat.zero_add k).symm).comp (f.app k), fun k => ?_,
    fun k γ x => ?_⟩, fun k x t => ?_⟩, fun k x => castLevel_heq _ _ _⟩
  · simp only [ContinuousMap.comp_apply, f.base, castLevel_base]
  · simp only [ContinuousMap.comp_apply, f.act, castLevel_act, blockSum_zero_left]
  · simp only [ContinuousMap.comp_apply, f.σ, ← castLevel_σ]

/-- Characterisation: `f □ 𝟙_X` is an isomorphism (`V ∧ X ∐_{U ∧ X} U ∧ X ≅ V ∧ X`); its inverse is
the inclusion of `V ∧ X` into the pushout. -/
theorem isIso_pushoutProduct_id {U V : PointedSSet.{u}} (f : U ⟶ V) (X : PointedSSet.{u}) :
    IsIso (PointedSSet.pushoutProduct f (𝟙 X)).hom := by
  let sq := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj PointedSSet.smash.{u}) f (𝟙 X)
  change IsIso sq.ι
  refine ⟨sq.inl, ?_, ?_⟩
  · apply sq.hom_ext
    · rw [reassoc_of% sq.inl_ι, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    · rw [reassoc_of% sq.inr_ι, sq.isPushout.w, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]
  · rw [sq.inl_ι, CategoryTheory.Functor.map_id]

/-- A pointed simplicial set out of which any two maps agree is a point in every degree
(its basepoint `∗ → Q` is an epimorphism, hence surjective in every degree). -/
lemma subsingleton_of_hom_ext {Q : PointedSSet.{u}}
    (h : ∀ (Z : PointedSSet.{u}) (a b : Q ⟶ Z), a = b) (k : SimplexCategory) :
    Subsingleton (Q.right.obj (op k)) := by
  have hQ : Epi Q.hom := ⟨fun u v huv => congrArg CommaMorphism.right
    (h (Under.mk (Q.hom ≫ u)) (Under.homMk u rfl) (Under.homMk v huv.symm))⟩
  have hs := (epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 hQ (op k))
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  rw [SSet.yonedaEquiv.symm.injective (toUnit_unique (SSet.yonedaEquiv.symm a)
    (SSet.yonedaEquiv.symm b))]

/-- If `A ⨿ B → A × B` is an epimorphism, any two maps out of `A ∧ B` agree (the smash
is then a quotient of its basepoint). -/
lemma smash_hom_ext {A B Z : PointedSSet.{u}} (hw : Epi (PointedSSet.wedgeInclusion A B))
    (a b : PointedSSet.smash.obj (A, B) ⟶ Z) : a = b := by
  suffices h : ∀ u v : Limits.pushout (PointedSSet.wedgeInclusion A B) (toUnit _) ⟶ Z.right,
      Limits.pushout.inr _ _ ≫ u = Limits.pushout.inr _ _ ≫ v → u = v from
    Under.UnderMorphism.ext (h a.right b.right ((Under.w a).trans (Under.w b).symm))
  intro u v hr
  refine Limits.pushout.hom_ext ?_ hr
  exact (cancel_epi (PointedSSet.wedgeInclusion A B)).1 (by
    rw [Limits.pushout.condition_assoc, Limits.pushout.condition_assoc, hr])

/-- Degenerate case (depends on the smash product): for `f : ∗ → V` and `g : ∗ → Y`, the source
`V ∧ ∗ ∐_{∗ ∧ ∗} ∗ ∧ Y` of `f □ g` is a point in every degree, since `V ∧ ∗ = ∗ = ∗ ∧ Y`. -/
theorem subsingleton_pushoutProduct_pt_left {V Y : PointedSSet.{u}} (f : pt.{u} ⟶ V)
    (g : pt.{u} ⟶ Y) (k : SimplexCategory) :
    Subsingleton ((PointedSSet.pushoutProduct f g).left.right.obj (op k)) := by
  have hV : Epi (PointedSSet.wedgeInclusion V pt) := by
    refine @IsSplitEpi.epi _ _ _ _ _ (IsSplitEpi.mk' ⟨fst _ _ ≫ Limits.coprod.inl, ?_⟩)
    rw [Category.assoc, PointedSSet.wedgeInclusion, Limits.coprod.inl_desc]
    exact CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (toUnit_unique _ _)
  have hY : Epi (PointedSSet.wedgeInclusion pt Y) := by
    refine @IsSplitEpi.epi _ _ _ _ _ (IsSplitEpi.mk' ⟨snd _ _ ≫ Limits.coprod.inr, ?_⟩)
    rw [Category.assoc, PointedSSet.wedgeInclusion, Limits.coprod.inr_desc]
    exact CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _)
      (by simp only [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  let sq := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj PointedSSet.smash.{u}) f g
  exact subsingleton_of_hom_ext (fun Z a b =>
    sq.hom_ext (smash_hom_ext (A := V) (B := pt) hV _ _) (smash_hom_ext (A := pt) (B := Y) hY _ _))
    k

/-- `χ_{a,b}(i) = i + b` for `i < a`, `χ_{a,b}(i) = i - a` otherwise. -/
theorem blockShuffle_val (a b : ℕ) (i : Fin (a + b)) :
    (Equiv.Perm.blockShuffle a b i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
  obtain ⟨i, hi⟩ := i
  change ((finCongr (Nat.add_comm b a) (finAddFlip ⟨i, hi⟩) : Fin (a + b)) : ℕ) = _
  rw [finCongr_apply, Fin.val_cast]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Nat.add_comm _ _
  · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]

/-- `(α + β)(i) = α(i)` for `i < a`, `(α + β)(i) = a + β(i - a)` otherwise. -/
theorem blockSum_val (a b : ℕ) (α : Equiv.Perm (Fin a)) (β : Equiv.Perm (Fin b))
    (i : Fin (a + b)) : (Equiv.Perm.blockSum a b (α, β) i : ℕ) =
      if h : (i : ℕ) < a then (α ⟨i, h⟩ : ℕ) else a + (β ⟨i - a, by omega⟩ : ℕ) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, j.isLt, dif_pos]
  · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [dif_neg (by omega)]
    congr 3
    ext
    simp only [Nat.add_sub_cancel_left]

/-- Conjugation by the shuffle swaps the blocks, `χ_{a,b} (α + β) = (β + α) χ_{a,b}` in
`Σ_{b+a}` after the cast `a + b = b + a`. -/
theorem permCongr_blockShuffle_mul (a b : ℕ) (α : Equiv.Perm (Fin a)) (β : Equiv.Perm (Fin b)) :
    (finCongr (Nat.add_comm a b)).permCongr
        (Equiv.Perm.blockShuffle a b * Equiv.Perm.blockSum a b (α, β)) =
      Equiv.Perm.blockSum b a (β, α) *
        (finCongr (Nat.add_comm a b)).permCongr (Equiv.Perm.blockShuffle a b) := by
  ext i
  simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, Equiv.Perm.coe_mul,
    Function.comp_apply, finCongr_symm]
  rw [blockShuffle_val, blockSum_val, blockSum_val]
  simp only [Fin.val_cast, blockShuffle_val]
  by_cases h : (i : ℕ) < a
  · have h1 : ((α ⟨i, h⟩ : Fin a) : ℕ) < a := (α _).isLt
    have h2 : ¬ (i : ℕ) + b < b := by omega
    simp only [h, h1, h2, dif_pos, if_pos, dif_neg, not_false_eq_true,
      Nat.add_sub_cancel, Nat.add_comm b]
  · have h2 : (i : ℕ) - a < b := by omega
    simp only [h, h2, dif_pos, dif_neg, if_false, not_false_eq_true,
      Nat.add_sub_cancel_left]
    split_ifs with h3
    · omega
    · rfl

/-- `castLevel` along `b = a` undoes `castLevel` along `a = b`. -/
lemma castLevel_castLevel (Y : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) (h' : b = a)
    (y : Y.X a) : castLevel Y h' (castLevel Y h y) = y := by
  subst h; rfl

/-- Two casts of a level of `Y` compose to one. -/
lemma castLevel_trans (Y : SymmetricSpectrum.{u}) {a b c : ℕ} (h : a = b) (h' : b = c)
    (y : Y.X a) : castLevel Y h' (castLevel Y h y) = castLevel Y (h.trans h') y := by
  subst h h'; rfl

/-- `σ(α · y, t) = (α + 1) · σ(y, t)`, the `m = 1` case of the equivariance of `σᵐ`. -/
lemma σ_act (Y : SymmetricSpectrum.{u}) (m : ℕ) (α : Equiv.Perm (Fin m)) (y : Y.X m)
    (t : OnePoint.sphere 1) :
    Y.σ m (Y.act m α y) t = Y.act (m + 1) (Equiv.Perm.blockSum m 1 (α, 1)) (Y.σ m y t) := by
  have h := Y.equivariant m 1 α 1 y t
  induction t using OnePoint.rec with
  | infty => simp only [Y.σ_infty, Y.act_base]
  | coe v =>
    have hv : ((fun _ => v 0 : Fin 1 → ℝ)) = v := funext fun i => by
      rw [Subsingleton.elim i 0]
    simpa only [SymmetricSpectrum.iterStructureMap, Nat.reduceAdd, map_one,
      Homeomorph.one_apply, Nat.add_zero, OnePoint.elim_some, Fin.last_zero, Fin.isValue,
      hv] using h

/-- `χ_{b,a} χ_{a,b} = 1` in `Σ_{b+a}`, after the cast `a + b = b + a`. -/
theorem blockShuffle_mul_permCongr (a b : ℕ) :
    Equiv.Perm.blockShuffle b a *
      (finCongr (Nat.add_comm a b)).permCongr (Equiv.Perm.blockShuffle a b) = 1 := by
  ext i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, finCongr_apply,
    finCongr_symm, Equiv.Perm.coe_one, id_eq]
  rw [blockShuffle_val, Fin.val_cast, blockShuffle_val, Fin.val_cast]
  split_ifs <;> omega

/-- The level map `y ↦ cast (χ_{a,b} · y) : Y_{a+b} → Y_{b+a}`. -/
def shuffleLevel (Y : SymmetricSpectrum.{u}) (a b : ℕ) : C(Y.X (a + b), Y.X (b + a)) :=
  (castLevel Y (Nat.add_comm a b)).comp
    ⟨Y.act (a + b) (Equiv.Perm.blockShuffle a b), (Y.act _ _).continuous⟩

/-- `shuffleLevel` is based. -/
lemma shuffleLevel_base (Y : SymmetricSpectrum.{u}) (a b : ℕ) :
    shuffleLevel Y a b (Y.base (a + b)) = Y.base (b + a) := by
  simp only [shuffleLevel, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Y.act_base,
    castLevel_base]

/-- `shuffleLevel` carries `α + β` on `Y_{a+b}` to `β + α` on `Y_{b+a}`. -/
lemma shuffleLevel_act (Y : SymmetricSpectrum.{u}) (a b : ℕ) (α : Equiv.Perm (Fin a))
    (β : Equiv.Perm (Fin b)) (y : Y.X (a + b)) :
    shuffleLevel Y a b (Y.act (a + b) (Equiv.Perm.blockSum a b (α, β)) y) =
      Y.act (b + a) (Equiv.Perm.blockSum b a (β, α)) (shuffleLevel Y a b y) := by
  simp only [shuffleLevel, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [← Homeomorph.mul_apply, ← map_mul, castLevel_act, castLevel_act, ← Homeomorph.mul_apply,
    ← map_mul, permCongr_blockShuffle_mul]

/-- `shuffleLevel Y b a` undoes `shuffleLevel Y a b`. -/
lemma shuffleLevel_shuffleLevel (Y : SymmetricSpectrum.{u}) (a b : ℕ) (y : Y.X (a + b)) :
    shuffleLevel Y b a (shuffleLevel Y a b y) = y := by
  simp only [shuffleLevel, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [castLevel_act Y (Nat.add_comm a b), ← Homeomorph.mul_apply, ← map_mul,
    blockShuffle_mul_permCongr, map_one, Homeomorph.one_apply, castLevel_castLevel]

/-- HSS's degree-`n` families `gₖ : Xₖ → Yₖ₊ₙ` (`X ⊗ GₙS⁰`, the new degree last), based
and `Σₖ`-equivariant for `Σₖ` on the first `k` letters of `k + n`. -/
@[ext] structure PrintShiftHom (X Y : SymmetricSpectrum.{u}) (n : ℕ) where
  /-- The components `gₖ : Xₖ → Yₖ₊ₙ`. -/
  app (k : ℕ) : C(X.X k, Y.X (k + n))
  /-- `gₖ` is based. -/
  base (k : ℕ) : app k (X.base k) = Y.base (k + n)
  /-- `gₖ(τ x) = (τ + 1) · gₖ(x)`, `Σₖ` on the first `k` letters of `k + n`. -/
  act (k : ℕ) (τ : Equiv.Perm (Fin k)) (x : X.X k) :
    app k (X.act k τ x) = Y.act (k + n) (Equiv.Perm.blockSum k n (τ, 1)) (app k x)

/-- The topology of the print's families, as for `Hom_Σ(X, Y)ₙ`: the k-ification of the
subspace topology of `∏ₖ C(Xₖ, Yₖ₊ₙ)`. -/
instance PrintShiftHom.instTopologicalSpace (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    TopologicalSpace (PrintShiftHom X Y n) :=
  @TopologicalSpace.compactlyGenerated.{u} _ (.induced PrintShiftHom.app inferInstance)

/-- The dictionary `f ↦ (cast (χ_{n,k} · fₖ))ₖ` into the print's families. -/
def SeqShiftHom.toPrint {X Y : SymmetricSpectrum.{u}} {n : ℕ}
    (f : SymmetricSpectrum.SeqShiftHom X Y n) : PrintShiftHom X Y n where
  app k := (shuffleLevel Y n k).comp (f.app k)
  base k := by simp only [ContinuousMap.comp_apply, f.base, shuffleLevel_base]
  act k τ x := by simp only [ContinuousMap.comp_apply, f.act, shuffleLevel_act]

/-- The inverse dictionary `g ↦ (cast (χ_{k,n} · gₖ))ₖ`. -/
def PrintShiftHom.toSeq {X Y : SymmetricSpectrum.{u}} {n : ℕ} (g : PrintShiftHom X Y n) :
    SymmetricSpectrum.SeqShiftHom X Y n where
  app k := (shuffleLevel Y k n).comp (g.app k)
  base k := by simp only [ContinuousMap.comp_apply, g.base, shuffleLevel_base]
  act k τ x := by simp only [ContinuousMap.comp_apply, g.act, shuffleLevel_act]

/-- The dictionary as a homeomorphism `Hom_Σ(X, Y)ₙ ≃ₜ` the print's families. -/
def printHomeomorph (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    SymmetricSpectrum.SeqShiftHom X Y n ≃ₜ PrintShiftHom X Y n where
  toFun := SeqShiftHom.toPrint
  invFun := PrintShiftHom.toSeq
  left_inv f := SymmetricSpectrum.SeqShiftHom.ext <| funext fun k =>
    ContinuousMap.ext fun x => shuffleLevel_shuffleLevel Y n k (f.app k x)
  right_inv g := PrintShiftHom.ext <| funext fun k =>
    ContinuousMap.ext fun x => shuffleLevel_shuffleLevel Y k n (g.app k x)
  continuous_toFun := by
    let _ : TopologicalSpace (SymmetricSpectrum.SeqShiftHom X Y n) :=
      .induced SymmetricSpectrum.SeqShiftHom.app inferInstance
    let _ : TopologicalSpace (PrintShiftHom X Y n) := .induced PrintShiftHom.app inferInstance
    exact (TopCat.toCompactlyGenerated.{u, u}.map (TopCat.ofHom ⟨SeqShiftHom.toPrint,
      continuous_induced_rng.2 <| continuous_pi fun k =>
        (ContinuousMap.continuous_postcomp (shuffleLevel Y n k)).comp
          ((continuous_apply k).comp continuous_induced_dom)⟩)).hom.hom.continuous
  continuous_invFun := by
    let _ : TopologicalSpace (SymmetricSpectrum.SeqShiftHom X Y n) :=
      .induced SymmetricSpectrum.SeqShiftHom.app inferInstance
    let _ : TopologicalSpace (PrintShiftHom X Y n) := .induced PrintShiftHom.app inferInstance
    exact (TopCat.toCompactlyGenerated.{u, u}.map (TopCat.ofHom ⟨PrintShiftHom.toSeq,
      continuous_induced_rng.2 <| continuous_pi fun k =>
        (ContinuousMap.continuous_postcomp (shuffleLevel Y k n)).comp
          ((continuous_apply k).comp continuous_induced_dom)⟩)).hom.hom.continuous

/-- Dictionary (HSS p. 67, `Hom_Σ(X, Y)ₙ = C^Σ_{T∗}(X ⊗ GₙS⁰, Y)`, the new degree last): the
library's `Hom_Σ(X, Y)ₙ` (new degree first, `Σₖ` on the last `k` letters of `n + k`) is
homeomorphic to the print's families `gₖ : Xₖ → Yₖ₊ₙ`, based and `Σₖ`-equivariant on the first `k`
letters of `k + n`, by `gₖ = cast ∘ χ_{n,k} ∘ fₖ` (`χ_{n,k}` the block shuffle, the cast along
`n + k = k + n`); the leftover action `permAct γ` (`γ + 1`, on the first `n` letters of `n + k`)
goes to postcomposition with `1 + γ` (on the last `n` letters of `k + n`), by `γ` and not `γ⁻¹`. -/
theorem seqShiftHom_print_dictionary (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    ∃ e : SymmetricSpectrum.SeqShiftHom X Y n ≃ₜ PrintShiftHom X Y n,
      (∀ f k x, (e f).app k x =
        castLevel Y (Nat.add_comm n k) (Y.act (n + k) (Equiv.Perm.blockShuffle n k) (f.app k x))) ∧
      ∀ γ f k x, (e (SymmetricSpectrum.SeqShiftHom.permAct X Y n γ f)).app k x =
        Y.act (k + n) (Equiv.Perm.blockSum k n (1, γ)) ((e f).app k x) :=
  ⟨printHomeomorph X Y n, fun _ _ _ => rfl, fun γ f k x => shuffleLevel_act Y n k γ 1 (f.app k x)⟩

/-- Dictionary at its edge `n = 0`: `χ_{0,k} = 1`, so the dictionary is the cast `0 + k = k + 0`
and `Hom_Σ(X, Y)₀` and the print's degree-`0` families have the same components. -/
theorem seqShiftHom_print_dictionary_zero (X Y : SymmetricSpectrum.{u}) :
    ∃ e : SymmetricSpectrum.SeqShiftHom X Y 0 ≃ₜ PrintShiftHom X Y 0,
      ∀ f k x, HEq ((e f).app k x) (f.app k x) := by
  refine ⟨printHomeomorph X Y 0, fun f k x => ?_⟩
  have h1 : Equiv.Perm.blockShuffle 0 k = 1 := by
    ext i
    rw [blockShuffle_val, if_neg (Nat.not_lt_zero _), Nat.sub_zero]
    rfl
  change HEq (castLevel Y (Nat.add_comm 0 k) (Y.act (0 + k) (Equiv.Perm.blockShuffle 0 k)
    (f.app k x))) (f.app k x)
  rw [h1, map_one, Homeomorph.one_apply]
  exact castLevel_heq _ _ _

/-- Dictionary value (HSS p. 67 against the library, `n = 1`, `k = 2`): on a point of
`Hom_Σ(X, Y)₁` the transposition `(0 1)` of `X₂` goes to the transposition `(1 2)` of the last two
letters of `Y₁₊₂`; on the print's families to the transposition `(0 1)` of the first two letters
of `Y₂₊₁`. -/
theorem seqShiftHom_one_two_swap {X Y : SymmetricSpectrum.{u}} :
    (∀ (f : SymmetricSpectrum.SeqShiftHom X Y 1) (x : X.X 2),
      f.app 2 (X.act 2 (Equiv.swap 0 1) x) = Y.act 3 (Equiv.swap 1 2) (f.app 2 x)) ∧
    ∀ (g : PrintShiftHom X Y 1) (x : X.X 2),
      g.app 2 (X.act 2 (Equiv.swap 0 1) x) = Y.act 3 (Equiv.swap 0 1) (g.app 2 x) := by
  refine ⟨fun f x => ?_, fun g x => ?_⟩
  · rw [f.act]
    exact congrArg (fun γ => Y.act 3 γ (f.app 2 x)) (Equiv.ext fun i => by fin_cases i <;> rfl)
  · rw [g.act]
    exact congrArg (fun γ => Y.act 3 γ (g.app 2 x)) (Equiv.ext fun i => by fin_cases i <;> rfl)

/-- Degenerate case: the leftover `Σₙ`-action on `Hom_S(X, Y)ₙ` fixes the zero map (it is based). -/
theorem shiftHom_permAct_zero (X Y : SymmetricSpectrum.{u}) (n : ℕ) :
    ∃ f : SymmetricSpectrum.ShiftHom X Y n, (∀ k x, f.1.app k x = Y.base (n + k)) ∧
      ∀ γ, SymmetricSpectrum.ShiftHom.permAct X Y n γ f = f :=
  ⟨⟨zeroSeq X Y n, fun _ _ _ => (Y.σ_base _ _).symm⟩, fun _ _ => rfl, fun _ =>
    SymmetricSpectrum.ShiftHom.ext (SymmetricSpectrum.SeqShiftHom.ext (funext fun _ =>
      ContinuousMap.ext fun _ => Y.act_base _ _))⟩

/-- A topological symmetric sequence (levels, basepoints, based `Σₙ`-actions) as a symmetric
spectrum with the zero structure maps `σ(x, t) = ∗`; `Hom_Σ(X, Y)` reads only these data. -/
def ofLevels (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)]
    (cg : ∀ n, CompactlyGeneratedSpace (X n))
    (wh : ∀ n (K : CompHaus.{u}) (f : C(K, X n)), IsClosed (Set.range f)) (base : ∀ n, X n)
    (act : ∀ n, Equiv.Perm (Fin n) →* (X n ≃ₜ X n))
    (act_base : ∀ n γ, act n γ (base n) = base n) : SymmetricSpectrum.{u} where
  X := X
  cg := cg
  wh := wh
  base := base
  act := act
  act_base := act_base
  σ n _ _ := base (n + 1)
  kcont_σ _ := Continuous.continuousGeneratedBy continuous_const
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant n m γ τ x p := by
    cases m with
    | zero =>
      induction p using OnePoint.rec with
      | infty => exact (act_base _ _).symm
      | coe v =>
        change act n γ x = act n (Equiv.Perm.blockSum n 0 (γ, τ)) x
        congr 2
        ext i
        rw [blockSum_val, dif_pos i.isLt]
    | succ m =>
      induction p using OnePoint.rec with
      | infty => exact (act_base _ _).symm
      | coe v => exact (act_base _ _).symm

/-- Zero-`σ` embedding: every topological symmetric sequence (levels, basepoints, based
`Σₙ`-actions) underlies a symmetric spectrum, with the zero structure maps, so `Hom_Σ(X, Y)`
accepts it: its degree-`n` points are exactly the based families `fₖ : Xₖ → Yₙ₊ₖ` with
`fₖ(γ x) = (1 + γ) · fₖ(x)`. -/
theorem seqShiftHom_ofLevels (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)]
    (cg : ∀ n, CompactlyGeneratedSpace (X n))
    (wh : ∀ n (K : CompHaus.{u}) (f : C(K, X n)), IsClosed (Set.range f)) (base : ∀ n, X n)
    (act : ∀ n, Equiv.Perm (Fin n) →* (X n ≃ₜ X n))
    (act_base : ∀ n γ, act n γ (base n) = base n) (Y : SymmetricSpectrum.{u}) (n : ℕ)
    (f : ∀ k, C(X k, Y.X (n + k))) :
    (∃ g : SymmetricSpectrum.SeqShiftHom (ofLevels X cg wh base act act_base) Y n, g.app = f) ↔
      (∀ k, f k (base k) = Y.base (n + k)) ∧
        ∀ k γ x, f k (act k γ x) = Y.act (n + k) (Equiv.Perm.blockSum n k (1, γ)) (f k x) :=
  ⟨fun ⟨g, hg⟩ => hg ▸ ⟨g.base, g.act⟩, fun ⟨hb, ha⟩ => ⟨⟨f, hb, ha⟩, rfl⟩⟩

/-- Dictionary, `Hom_S(X, Y)ₙ`: on a point `f`, the print's components `gₖ = χ_{n,k} ∘ fₖ` commute
with the structure maps up to moving the sphere letter from the end of `k + n + 1` to place `k`
(between `X`'s block and the shift block), `gₖ₊₁(σ(x, t)) = (1 + χ_{n,1}) · σ(gₖ(x), t)` in
`Y_{k+1+n}`; and `ShiftHom.permAct γ` goes to postcomposition with `1 + γ`, by `γ`. Not claimed: a
dictionary with the print's left-handed spectra (`S¹ ∧ Xₙ`), which the library does not have. -/
theorem shiftHom_print_dictionary (X Y : SymmetricSpectrum.{u}) (n : ℕ)
    (f : SymmetricSpectrum.ShiftHom X Y n) :
    (∀ k x t, (SeqShiftHom.toPrint f.1).app (k + 1) (X.σ k x t) =
      castLevel Y (Nat.add_right_comm k n 1)
        (Y.act (k + n + 1) ((finCongr (Nat.add_assoc k n 1).symm).permCongr
          (Equiv.Perm.blockSum k (n + 1) (1, Equiv.Perm.blockShuffle n 1)))
          (Y.σ (k + n) ((SeqShiftHom.toPrint f.1).app k x) t))) ∧
      ∀ γ k x, (SeqShiftHom.toPrint (SymmetricSpectrum.ShiftHom.permAct X Y n γ f).1).app k x =
        Y.act (k + n) (Equiv.Perm.blockSum k n (1, γ)) ((SeqShiftHom.toPrint f.1).app k x) := by
  refine ⟨fun k x t => ?_, fun γ k x => shuffleLevel_act Y n k γ 1 (f.1.app k x)⟩
  change shuffleLevel Y n (k + 1) (f.1.app (k + 1) (X.σ k x t)) = castLevel Y _ (Y.act _ _
    (Y.σ (k + n) (shuffleLevel Y n k (f.1.app k x)) t))
  rw [f.comm_σ]
  simp only [shuffleLevel, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [← castLevel_σ, σ_act, castLevel_act Y (congrArg (· + 1) (Nat.add_comm n k)),
    ← Homeomorph.mul_apply, ← map_mul, castLevel_act, castLevel_act, castLevel_trans]
  refine congrArg (fun γ => Y.act (k + 1 + n) γ _) (Equiv.ext fun i => Fin.ext ?_)
  simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, Equiv.Perm.coe_mul,
    Function.comp_apply, finCongr_symm, blockShuffle_val, blockSum_val, Equiv.Perm.coe_one,
    id_eq, Fin.val_mk]
  split_ifs <;> omega

end SimplicialEnrichment.Sanity

end

open OnePoint Equiv.Perm _root_.SymmetricSpectrum

noncomputable section

namespace SimplicialEnrichment.ShiftHomOne

/-- The inverse of a block sum on the first block.
Witness: uncited. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
      Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]

/-- The inverse of a block sum on the second block.
Witness: uncited. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
      Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]

/-- `Σn` permutes the coordinates of a finite point of `Sⁿ`.
Witness: uncited. -/
theorem sphereAct_coe (n : ℕ) (γ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    sphereAct n γ (x : sphere n) = ((fun i => x (γ.symm i) : Fin n → ℝ) : sphere n) :=
  rfl

/-- Concatenating permuted coordinates is permuting by the block sum.
Witness: uncited. -/
theorem append_perm {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    Fin.append (fun i => a (γ.symm i)) (fun j => b (τ.symm j)) =
      fun k => Fin.append a b ((Equiv.Perm.blockSum n m (γ, τ)).symm k) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, blockSum_symm_castAdd, Fin.append_left]
  · rw [Fin.append_right, blockSum_symm_natAdd, Fin.append_right]

/-- The structure maps `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹` of the sphere spectrum.
Witness: uncited. -/
def topSphereσ (n : ℕ) (x : sphere n) (t : sphere 1) : sphere (n + 1) :=
  sphereSmash n 1 (x, t)

/-- `σᵐ : Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` of the sphere spectrum concatenates coordinates.
Witness: uncited. -/
theorem iter_sphere (n : ℕ) : ∀ (m : ℕ) (a : Fin n → ℝ) (v : Fin m → ℝ),
    iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m (a : sphere n) (v : sphere m) =
      ((Fin.append a v : Fin (n + m) → ℝ) : sphere (n + m))
  | 0, a, v => congrArg OnePoint.some (funext fun i => (Fin.append_left a v i).symm)
  | m + 1, a, v => by
    show topSphereσ (n + m) (iterStructureMap _ topSphereσ n m (a : sphere n)
      ((Fin.init v : Fin m → ℝ) : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1) = _
    rw [iter_sphere n m a (Fin.init v)]
    show ((Fin.append (Fin.append a (Fin.init v)) (fun _ : Fin 1 => v (Fin.last m)) :
      Fin (n + m + 1) → ℝ) : sphere (n + m + 1)) = _
    rw [Fin.append_right_eq_snoc, ← Fin.append_snoc, Fin.snoc_init_self]

/-- `σᵐ(x, ∞) = ∞` in the sphere spectrum.
Witness: uncited. -/
theorem iter_sphere_infty (n m : ℕ) (x : sphere n) :
    iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m x ∞ = ∞ := by
  cases m <;> rfl

/-- `σᵐ(∞, p) = ∞` in the sphere spectrum. -/
theorem iter_sphere_base (n : ℕ) : ∀ (m : ℕ) (p : sphere m),
    iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m ∞ p = ∞
  | 0, p => by cases p <;> rfl
  | m + 1, p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show topSphereσ (n + m) (iterStructureMap _ topSphereσ n m ∞ _) _ = ∞
      rw [iter_sphere_base n m]
      rfl

/-- Every `σᵐ : Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` of the sphere data is `Σn × Σm`-equivariant.
Witness: uncited. -/
theorem sphere_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (x : sphere n) (p : sphere m) :
    iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m (sphereAct n γ x) (sphereAct m τ p) =
      sphereAct (n + m) (blockSum n m (γ, τ))
        (iterStructureMap (fun k => (∞ : sphere k)) topSphereσ n m x p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [show sphereAct m τ ∞ = ∞ from rfl, iter_sphere_infty, iter_sphere_infty]
    rfl
  | coe v =>
    induction x using OnePoint.rec with
    | infty =>
      rw [show sphereAct n γ ∞ = ∞ from rfl, iter_sphere_base, iter_sphere_base]
      rfl
    | coe a =>
      rw [sphereAct_coe, sphereAct_coe, iter_sphere, iter_sphere, sphereAct_coe, append_perm]

/-- The topological sphere spectrum `𝕊`: `Sₙ = Sⁿ`, `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹`, `Σn` permuting
coordinates.
Witness: uncited. -/
def topSphereSpectrum : SymmetricSpectrum.{0} where
  X := sphere
  cg _ := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base _ := ∞
  act := sphereAct
  act_base _ _ := rfl
  σ := topSphereσ
  kcont_σ n := Continuous.continuousGeneratedBy (sphereSmash n 1).continuous
  σ_base _ _ := rfl
  σ_infty _ x := by cases x <;> rfl
  equivariant := sphere_equivariant

/-- The point `0 ∈ S¹`, the front coordinate prepended by the degree-`1` map.
Witness: uncited. -/
def frontPt : sphere 1 := ((fun _ => (0 : ℝ) : Fin 1 → ℝ) : sphere 1)

/-- The component `fₖ : Sᵏ → S¹⁺ᵏ`, `x ↦ (0, x)`, `∞ ↦ ∞`, of the degree-`1` map.
Witness: uncited. -/
def frontComp (k : ℕ) : C(sphere k, sphere (1 + k)) :=
  (sphereSmash 1 k).comp ((ContinuousMap.const _ frontPt).prodMk (ContinuousMap.id _))

/-- `fₖ` on a finite point prepends `0`.
Witness: uncited. -/
theorem frontComp_coe (k : ℕ) (a : Fin k → ℝ) :
    frontComp k (a : sphere k) =
      ((Fin.append (fun _ : Fin 1 => (0 : ℝ)) a : Fin (1 + k) → ℝ) : sphere (1 + k)) :=
  rfl

/-- The degree-`1` point `x ↦ (0, x)` of `Hom_Σ(𝕊, 𝕊)₁`: based, and `Σₖ`-equivariant for `Σₖ`
acting on the last `k` of the `1 + k` coordinates.
Witness: uncited. -/
def frontSeqShiftHom : SeqShiftHom topSphereSpectrum topSphereSpectrum 1 where
  app := frontComp
  base _ := rfl
  act k γ x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      change frontComp k (sphereAct k γ (a : sphere k)) =
        sphereAct (1 + k) (blockSum 1 k (1, γ)) (frontComp k (a : sphere k))
      rw [sphereAct_coe, frontComp_coe, frontComp_coe, sphereAct_coe, ← append_perm]

/-- The degree-`1` point `x ↦ (0, x)` of `Hom_S(𝕊, 𝕊)₁`: prepending commutes with the structure
maps, which append, `(0, (x, t)) = ((0, x), t)`.
Witness: uncited. -/
def frontShiftHom : ShiftHom topSphereSpectrum topSphereSpectrum 1 where
  toSeqShiftHom := frontSeqShiftHom
  comm_σ k x t := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      induction t using OnePoint.rec with
      | infty => rfl
      | coe b =>
        change frontComp (k + 1) (sphereSmash k 1 ((a : sphere k), (b : sphere 1))) =
          sphereSmash (1 + k) 1 (frontComp k (a : sphere k), (b : sphere 1))
        rw [frontComp_coe]
        change frontComp (k + 1) ((Fin.append a b : Fin (k + 1) → ℝ) : sphere (k + 1)) = _
        rw [frontComp_coe]
        change _ = ((Fin.append (Fin.append (fun _ : Fin 1 => (0 : ℝ)) a) b :
          Fin (1 + k + 1) → ℝ) : sphere (1 + k + 1))
        rw [Fin.append_assoc]
        rfl

/-- The degree-`1` point is not the zero family: `f₀(0) = 0 ≠ ∞`.
Witness: uncited. -/
theorem frontShiftHom_ne_zero :
    frontShiftHom.toSeqShiftHom.app 0 ((fun i => i.elim0 : Fin 0 → ℝ) : sphere 0) ≠ ∞ :=
  OnePoint.coe_ne_infty _

/-- Every component `fₖ : Sᵏ → S¹⁺ᵏ` of the degree-`1` point is injective.
Witness: uncited. -/
theorem frontShiftHom_injective (k : ℕ) :
    Function.Injective (frontShiftHom.toSeqShiftHom.app k) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe b => exact absurd h.symm (OnePoint.coe_ne_infty _)
  | coe a =>
    induction y using OnePoint.rec with
    | infty => exact absurd h (OnePoint.coe_ne_infty _)
    | coe b =>
      have h' := OnePoint.coe_injective h
      refine congrArg OnePoint.some (funext fun i => ?_)
      have := congrFun h' (Fin.natAdd 1 i)
      simpa [Fin.append_right] using this

/-- A point of `Hom_Σ(𝕊, 𝕊)₁` that is the degree-`1` point with its level-`0` component replaced by
the zero map: `f₀ = ∗` and `fₖ(x) = (0, x)` for `k ≥ 1` (`Σ₀` is trivial, so `f₀` is equivariant).
Witness: uncited. -/
def frontDropSeqShiftHom : SeqShiftHom topSphereSpectrum topSphereSpectrum 1 where
  app
    | 0 => ContinuousMap.const _ ∞
    | k + 1 => frontComp (k + 1)
  base
    | 0 => rfl
    | _ + 1 => rfl
  act
    | 0, _, _ => (topSphereSpectrum.act_base _ _).symm
    | k + 1, γ, x => frontSeqShiftHom.act (k + 1) γ x

/-- Separation of the own clause of `Hom_S(𝕊, 𝕊)₁` from its parent `Hom_Σ(𝕊, 𝕊)₁`:
`frontDropSeqShiftHom` meets every clause of a point of `Hom_Σ` but is the underlying point of no
point of `Hom_S`, since `f₁(σ(x, 0)) = (0, 0) ≠ ∞ = σ(f₀(x), 0)`; so `comm_σ` is not redundant.
Witness: uncited. -/
theorem frontDropSeqShiftHom_not_shiftHom :
    ¬ ∃ g : ShiftHom topSphereSpectrum topSphereSpectrum 1,
      g.toSeqShiftHom = frontDropSeqShiftHom := by
  rintro ⟨g, hg⟩
  have h := g.comm_σ 0 ((fun i => i.elim0 : Fin 0 → ℝ) : sphere 0) frontPt
  rw [hg] at h
  exact OnePoint.coe_ne_infty _ h

/-- A family of based maps `fₖ : Sᵏ → S¹⁺ᵏ` on the sphere spectrum: `x ↦ (0, x)`, except that in
level `2` the first two coordinates are then swapped, `(x₀, x₁) ↦ (x₀, 0, x₁)`.
Witness: uncited. -/
def swapFrontComp : ∀ k, C(sphere k, sphere (1 + k))
  | 2 => ⟨fun x => topSphereSpectrum.act (1 + 2) (Equiv.swap 0 1) (frontComp 2 x),
      (topSphereSpectrum.act (1 + 2) (Equiv.swap 0 1)).continuous.comp (frontComp 2).continuous⟩
  | k => frontComp k

/-- Non-example at the sphere spectrum: the family `swapFrontComp` is continuous but is
not `Σ₂`-equivariant for `Σ₂` acting on the last two of three coordinates (at `(1, 2)` and the
swap, the first coordinate is `2` on one side and `1` on the other), so it is not a point of
`Hom_Σ(𝕊, 𝕊)₁`. -/
theorem swapFrontComp_not_seqShiftHom :
    ¬ ∃ g : SeqShiftHom topSphereSpectrum topSphereSpectrum 1, g.app = swapFrontComp := by
  refine Sanity.not_seqShiftHom_of_not_equivariant (X := topSphereSpectrum)
    (Y := topSphereSpectrum) swapFrontComp 2 (Equiv.swap 0 1)
    ((![1, 2] : Fin 2 → ℝ) : sphere 2) fun h => ?_
  have h1 : Fin.append (fun _ : Fin 1 => (0 : ℝ))
        (fun j => (![1, 2] : Fin 2 → ℝ) ((Equiv.swap 0 1).symm j)) ((Equiv.swap 0 1).symm 0) =
      Fin.append (fun _ : Fin 1 => (0 : ℝ)) (![1, 2] : Fin 2 → ℝ)
        ((Equiv.swap 0 1).symm ((blockSum 1 2 (1, Equiv.swap 0 1)).symm 0)) :=
    congrFun (OnePoint.coe_injective h) 0
  have e1 : (blockSum 1 2 (1, Equiv.swap 0 1)).symm 0 = 0 :=
    blockSum_symm_castAdd (1 : Equiv.Perm (Fin 1)) (Equiv.swap 0 1) 0
  have e2 : (Equiv.swap (0 : Fin (1 + 2)) 1).symm 0 = Fin.natAdd 1 (0 : Fin 2) := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_left _ _
  have e3 : (Equiv.swap (0 : Fin 2) 1).symm 0 = 1 := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_left _ _
  rw [e1, e2, Fin.append_right, Fin.append_right, e3] at h1
  norm_num at h1

/-- The point `(0, 1) ∈ S²`, the two front coordinates prepended by the degree-`2` map.
Witness: uncited. -/
noncomputable def frontPt2 : sphere 2 := ((![0, 1] : Fin 2 → ℝ) : sphere 2)

/-- The component `fₖ : Sᵏ → S²⁺ᵏ`, `x ↦ (0, 1, x)`, `∞ ↦ ∞`, of a degree-`2` map.
Witness: uncited. -/
noncomputable def front2Comp (k : ℕ) : C(sphere k, sphere (2 + k)) :=
  (sphereSmash 2 k).comp ((ContinuousMap.const _ frontPt2).prodMk (ContinuousMap.id _))

/-- `fₖ` on a finite point prepends `(0, 1)`.
Witness: uncited. -/
theorem front2Comp_coe (k : ℕ) (a : Fin k → ℝ) :
    front2Comp k (a : sphere k) =
      ((Fin.append (![0, 1] : Fin 2 → ℝ) a : Fin (2 + k) → ℝ) : sphere (2 + k)) :=
  rfl

/-- The degree-`2` point `x ↦ (0, 1, x)` of `Hom_Σ(𝕊, 𝕊)₂`: based, and `Σₖ`-equivariant for `Σₖ`
acting on the last `k` of the `2 + k` coordinates.
Witness: uncited. -/
noncomputable def front2SeqShiftHom : SeqShiftHom topSphereSpectrum topSphereSpectrum 2 where
  app := front2Comp
  base _ := rfl
  act k γ x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      change front2Comp k (sphereAct k γ (a : sphere k)) =
        sphereAct (2 + k) (blockSum 2 k (1, γ)) (front2Comp k (a : sphere k))
      rw [sphereAct_coe, front2Comp_coe, front2Comp_coe, sphereAct_coe, ← append_perm]
      rfl

/-- The leftover `Σₙ`-action of the symmetric sequence `Hom_Σ(𝕊, 𝕊)` (Hovey–Shipley–Smith,
Symmetric spectra, printed p. 67, pdf p. 67), seen at a degree-`2` point: the swap does not fix
`x ↦ (0, 1, x)`, so this action is not trivial. -/
theorem front2SeqShiftHom_swap_ne :
    SeqShiftHom.permAct _ _ 2 (Equiv.swap 0 1) front2SeqShiftHom ≠ front2SeqShiftHom := by
  intro h
  have h0 := congrArg (fun f : SeqShiftHom topSphereSpectrum topSphereSpectrum 2 =>
    f.app 0 ((fun i => i.elim0 : Fin 0 → ℝ) : sphere 0)) h
  have h1 : Fin.append (![0, 1] : Fin 2 → ℝ) (fun i => i.elim0 : Fin 0 → ℝ)
        ((blockSum 2 0 (Equiv.swap 0 1, 1)).symm (Fin.castAdd 0 0)) =
      Fin.append (![0, 1] : Fin 2 → ℝ) (fun i => i.elim0 : Fin 0 → ℝ) (Fin.castAdd 0 0) :=
    congrFun (OnePoint.coe_injective h0) (Fin.castAdd 0 0)
  have e : (Equiv.swap (0 : Fin 2) 1).symm 0 = 1 := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_left _ _
  rw [blockSum_symm_castAdd, e, Fin.append_left, Fin.append_left] at h1
  norm_num at h1

end SimplicialEnrichment.ShiftHomOne

namespace SimplicialEnrichment.Sanity

open CategoryTheory MonoidalCategory

/-- The loop functor `Ω = (−)^{S¹} = Map_{S∗}(S¹, −)` of pointed simplicial sets, `S¹ = Δ[1]/∂Δ[1]`,
as an S∗-functor: an `n`-simplex `f : X × Δ[n] → Y` of `Map_{S∗}(X, Y)` goes to the `n`-simplex
`(g, s) ↦ f ∘ (g, s)` of `Map_{S∗}(ΩX, ΩY)`; on a map `g` it is postcomposition with `g`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.3, printed p. 8, pdf p. 8 (the loop functor
of pointed simplicial sets).
See more: Schwede, Symmetric spectra, Example 3.6, printed p. 36, pdf p. 37 (loops on pointed
simplicial sets). -/
noncomputable def loopSFunctor : PointedSSet.PointedSimplicialFunctor.{0} where
  toFunctor := SimplicialPowerFunctor.powerFunctor PointedSSet.circle
  map := SimplicialPowerFunctor.enrich PointedSSet.circle
  map_zero := SimplicialPowerFunctor.enrich_zero _
  map_id := SimplicialPowerFunctor.enrich_id _
  map_comp := SimplicialPowerFunctor.enrich_comp _

/-- Separation from the degenerate S∗-functors (constant at `∗`, or sending `S¹` to a point; also
the identity, see `idSFunctor_obj_circle_subsingleton`): the loop space `ΩS¹` of the simplicial
circle `S¹ = Δ[1]/∂` is not a point in degree `0`; the fundamental loop is not the constant loop. -/
theorem loopSFunctor_obj_circle_not_subsingleton :
    ¬ Subsingleton ((loopSFunctor.toFunctor.obj
      (SimplicialPowerFunctor.sphereSpectrum.level 1)).right.obj
        (Opposite.op (SimplexCategory.mk 0))) :=
  SimplicialPowerFunctor.powerSpectrum_circle_not_subsingleton

/-- The identity S∗-functor sends the simplicial circle `S¹ = Δ[1]/∂` to a simplicial set with one
vertex: every vertex of `Δ[1]` lies on `∂Δ[1]`, so the only `0`-simplex of `S¹` is the basepoint.
With `loopSFunctor_obj_circle_not_subsingleton`, the loop functor is not the identity. -/
theorem idSFunctor_obj_circle_subsingleton :
    Subsingleton ((idSFunctor.{0}.toFunctor.obj
      (SimplicialPowerFunctor.sphereSpectrum.level 1)).right.obj
        (Opposite.op (SimplexCategory.mk 0))) := by
  have h : ∀ z : SimplicialPowerFunctor.OpenCube 1 (Opposite.op (SimplexCategory.mk 0)), False :=
    fun z => z.2 0 (by rw [SSet.boundary_obj_eq_univ 0 1]; exact Set.mem_univ _)
  refine ⟨fun x y => ?_⟩
  change Option (SimplicialPowerFunctor.OpenCube 1 _) at x y
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some w => exact (h w).elim
  | some v => exact (h v).elim

/-- The based path functor `P = (−)^{Δ[1]} = Map_{S∗}(Δ[1], −)`, `Δ[1]` pointed at `0`, as an
S∗-functor (the same construction as the loop functor, with `Δ[1]` in place of `S¹`).
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.3, printed p. 8, pdf p. 8. -/
noncomputable def pathSFunctor : PointedSSet.PointedSimplicialFunctor.{0} where
  toFunctor := SimplicialPowerFunctor.powerFunctor SimplicialPowerFunctor.interval
  map := SimplicialPowerFunctor.enrich SimplicialPowerFunctor.interval
  map_zero := SimplicialPowerFunctor.enrich_zero _
  map_id := SimplicialPowerFunctor.enrich_id _
  map_comp := SimplicialPowerFunctor.enrich_comp _

/-- Loops are paths: the S∗-natural transformation `Ω → P` precomposing a loop `S¹ × Δ[m] → X`
with the quotient map `Δ[1] → Δ[1]/∂Δ[1] = S¹`.
This realises the notion of S∗-natural transformation of Hovey–Shipley–Smith, Symmetric spectra,
Definition 1.2.8, printed p. 8, pdf p. 8. The cited pages give no example of an S∗-natural
transformation. -/
noncomputable def loopToPathSNatTrans :
    PointedSSet.PointedSimplicialNatTrans loopSFunctor pathSFunctor where
  app := SimplicialPowerFunctor.precomp SimplicialPowerFunctor.intervalToCircle
  map_app := SimplicialPowerFunctor.precomp_enrich _

/-- Separation from the zero transformation `Ω → P` (which is S∗-natural; not proved here): the
fundamental loop of `S¹` goes to a path that is not the constant path. -/
theorem loopToPathSNatTrans_fundLoop_ne_base :
    (loopToPathSNatTrans.app.app (SimplicialPowerFunctor.sphereSpectrum.level 1)).right.app _
        SimplicialPowerFunctor.fundLoopSimplex ≠
      (PointedSSet.mappingSpace SimplicialPowerFunctor.interval
        (SimplicialPowerFunctor.sphereSpectrum.level 1)).hom.app _ PUnit.unit :=
  SimplicialPowerFunctor.precomp_fundLoop_ne_base

/-- The loop spectrum `𝕊^{S¹}` of the simplicial sphere spectrum `𝕊` (`Sⁿ = Δ[1]ⁿ/∂`), as the
prolongation of the loop functor: `(Ω𝕊)ₙ = Map_{S∗}(S¹, Sⁿ)`, with `Σₙ` acting by `Ω` of the
action on `Sⁿ` and structure map `Ω(σₙ)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.9, printed p. 8, pdf p. 8, where
an S∗-functor is prolonged to symmetric spectra. This term is that assertion at `R = Ω`,
`X = 𝕊`; the equivariance is proved in `powerSpectrum` from that of `𝕊`, not from `map_comp`. -/
noncomputable def sphereLoopProlongation :
    loopSFunctor.Prolongation SimplicialPowerFunctor.sphereSpectrum where
  spectrum := SimplicialPowerFunctor.powerSpectrum SimplicialPowerFunctor.sphereSpectrum
    PointedSSet.circle
  iso _ := Iso.refl _
  act _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  σ _ := by
    simp only [Iso.refl_hom, Under.id_right]
    rfl

/-- Separation of the pair `(Ω, 𝕊)` from the trivial prolongation (of the trivial spectrum,
levelwise a point) and from `𝕊` along the identity (`𝕊₁` has one vertex, see
`idSFunctor_obj_circle_subsingleton`); it holds of every prolongation of `𝕊` along `Ω`: the
prolongation `Ω𝕊` is not a point in level `1`, degree `0`. -/
theorem sphereLoopProlongation_not_subsingleton :
    ¬ Subsingleton ((sphereLoopProlongation.spectrum.X 1).obj
      (Opposite.op (SimplexCategory.mk 0))) :=
  SimplicialPowerFunctor.powerSpectrum_circle_not_subsingleton

/-- The based path spectrum `𝕊^{Δ[1]}` of the simplicial sphere spectrum, as the prolongation of
the based path functor: `(P𝕊)ₙ = Map_{S∗}(Δ[1], Sⁿ)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.9, printed p. 8, pdf p. 8
(prolongation of an S∗-functor to symmetric spectra). -/
noncomputable def spherePathProlongation :
    pathSFunctor.Prolongation SimplicialPowerFunctor.sphereSpectrum where
  spectrum := SimplicialPowerFunctor.powerSpectrum SimplicialPowerFunctor.sphereSpectrum
    SimplicialPowerFunctor.interval
  iso _ := Iso.refl _
  act _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  σ _ := by
    simp only [Iso.refl_hom, Under.id_right]
    rfl

/-- The source's assertion on S∗-natural transformations (an instance of
`PointedSimplicialNatTrans.exists_prolongation_hom`, true of every `τ`, using `map_app` on the
`1`-simplices `σₙ`), at the term: the transformation `Ω → P` prolongs to a map of symmetric spectra
`Ω𝕊 → P𝕊`, levelwise precomposition with `Δ[1] → S¹` (the component at `𝕊` only).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.9, printed p. 8, pdf p. 8, where
an S∗-natural transformation induces a map of the prolonged symmetric spectra. -/
theorem loopToPathSNatTrans_prolongs :
    ∃ φ : sphereLoopProlongation.spectrum ⟶ spherePathProlongation.spectrum, ∀ n,
      SSet.SymmetricSpectrum.Hom.app φ n = (sphereLoopProlongation.iso n).hom.right ≫
        (loopToPathSNatTrans.app.app (SimplicialPowerFunctor.sphereSpectrum.level n)).right ≫
          (spherePathProlongation.iso n).inv.right :=
  PointedSimplicialNatTrans.exists_prolongation_hom loopToPathSNatTrans _ _

/-- The prolongation of `Ω → P` at the term, with what separates it from the zero map: a map of
symmetric spectra `Ω𝕊 → P𝕊`, levelwise precomposition with `Δ[1] → S¹`, that sends the
fundamental loop of `S¹` in level `1` to a path that is not the constant path (unlike
`loopToPathSNatTrans_prolongs`, this does not hold of the zero transformation). -/
theorem loopToPathSNatTrans_prolongs_ne_zero :
    ∃ φ : sphereLoopProlongation.spectrum ⟶ spherePathProlongation.spectrum, (∀ n,
      SSet.SymmetricSpectrum.Hom.app φ n = (sphereLoopProlongation.iso n).hom.right ≫
        (loopToPathSNatTrans.app.app (SimplicialPowerFunctor.sphereSpectrum.level n)).right ≫
          (spherePathProlongation.iso n).inv.right) ∧
      (SSet.SymmetricSpectrum.Hom.app φ 1).app _ SimplicialPowerFunctor.fundLoopSimplex ≠
        (PointedSSet.mappingSpace SimplicialPowerFunctor.interval
          (SimplicialPowerFunctor.sphereSpectrum.level 1)).hom.app _ PUnit.unit := by
  obtain ⟨φ, hφ⟩ := loopToPathSNatTrans_prolongs
  refine ⟨φ, hφ, ?_⟩
  rw [hφ 1]
  exact SimplicialPowerFunctor.precomp_fundLoop_ne_base

/-- The power `𝕊^{S¹}` of the simplicial sphere spectrum by the simplicial circle, the loop
spectrum, with levels `Map_{S∗}(S¹, Sⁿ)` on the nose, `Σₙ` acting by postcomposition and
`σ(f, t) = σₙ ∘ (f, t)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.3, printed p. 8, pdf p. 8.
See more: Schwede, Symmetric spectra, printed p. 37, pdf p. 38 (the loop spectrum). -/
noncomputable def sphereLoopPower :
    SSet.SymmetricSpectrum.Power SimplicialPowerFunctor.sphereSpectrum PointedSSet.circle.{0} where
  spectrum := SimplicialPowerFunctor.powerSpectrum _ _
  iso _ := Iso.refl _
  act _ _ _ _ := rfl
  σ _ _ _ _ := rfl

/-- The spectrum of `sphereLoopPower` is that of `sphereLoopProlongation`. This holds by `rfl`,
since both terms are built from the same `powerSpectrum`. HSS print this as the definition of
`X^K`, not as a theorem.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.3, p. 8. -/
theorem sphereLoopPower_eq_prolongation :
    sphereLoopPower.spectrum = sphereLoopProlongation.spectrum :=
  rfl

/-- Separation from the degenerate power `X^∗` on record (levelwise a point, see
`Power.subsingleton_pt`): the loop spectrum `𝕊^{S¹}` is not a point in level `1`, degree `0`. -/
theorem sphereLoopPower_not_subsingleton :
    ¬ Subsingleton ((sphereLoopPower.spectrum.X 1).obj (Opposite.op (SimplexCategory.mk 0))) :=
  SimplicialPowerFunctor.powerSpectrum_circle_not_subsingleton

/-- Every power `X^{S¹}` is a prolongation of `X` along the loop functor, with the same spectrum
and the same level isomorphisms: the action clause of the prolongation is the action clause of
the power, and its structure-map clause `R(σₙ)` is the power's `σ(f, t) = σₙ ∘ (f, t)`. -/
noncomputable def Power.toProlongation {X : SSet.SymmetricSpectrum.{0}}
    (P : X.Power PointedSSet.circle) : loopSFunctor.Prolongation X where
  spectrum := P.spectrum
  iso := P.iso
  act n γ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun f => ?_)
    exact Subtype.ext (P.act n γ k f)
  σ n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact Subtype.ext (P.σ n k p.1 p.2)

/-- The source's definition of `X^K` as the prolongation of `(−)^K`, at `K = S¹`: every power
`X^{S¹}` carries a prolongation of `X` along the loop functor with the same spectrum (the content
is in the action and structure-map clauses of `Power.toProlongation`). -/
theorem Power.exists_prolongation {X : SSet.SymmetricSpectrum.{0}}
    (P : X.Power PointedSSet.circle) :
    ∃ Q : loopSFunctor.Prolongation X, Q.spectrum = P.spectrum :=
  ⟨Power.toProlongation P, rfl⟩

/-- The evaluation homotopy `𝕊^{Δ[1]} ∧ Δ[1]₊ → 𝕊`, `(γ, s) ↦ γ(s)`, of based paths in the
simplicial sphere spectrum: a `1`-simplex of `Map_{Sp^Σ}(𝕊^{Δ[1]}, 𝕊)`, from the zero map
(paths start at the basepoint) to evaluation at the end of the path.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.3, p. 8.
See more: Schwede, Symmetric spectra, Example 3.6, p. 36. The term is the adjoint of the identity
of `𝕊^{Δ[1]}`, read on `Δ[1]₊`. -/
noncomputable def pathEvaluation :
    SSet.SymmetricSpectrum.HalfSmashHom
      (SimplicialPowerFunctor.powerSpectrum SimplicialPowerFunctor.sphereSpectrum
        SimplicialPowerFunctor.interval)
      SimplicialPowerFunctor.interval.right SimplicialPowerFunctor.sphereSpectrum where
  app _ := SimplicialPowerFunctor.evalMap _ _
  base n := SimplicialPowerFunctor.evalMap_base _ _ n
  act n γ := SimplicialPowerFunctor.evalMap_act _ _ n γ
  σ n := SimplicialPowerFunctor.evalMap_σ _ _ n

/-- The evaluation homotopy starts at the zero map: restricted to the basepoint `0` of `Δ[1]`,
every level is constant at the basepoint, since paths start at the basepoint. This is the
statement on 1-simplices in Hovey–Shipley–Smith, Symmetric spectra, p. 10, made at the level of
the term. -/
theorem pathEvaluation_start (n : ℕ) :
    ((SimplicialPowerFunctor.powerSpectrum SimplicialPowerFunctor.sphereSpectrum
        SimplicialPowerFunctor.interval).X n ◁ SimplicialPowerFunctor.interval.hom) ≫
        pathEvaluation.app n =
      CategoryTheory.CartesianMonoidalCategory.toUnit _ ≫
        SimplicialPowerFunctor.sphereSpectrum.base n :=
  SimplicialPowerFunctor.evalMap_basepoint _ _ n

/-- Separation from the zero `1`-simplex on record (`mappingSpace_trivial_unique`, the only
simplex out of `∗`): in level `1` the evaluation homotopy is not the zero map. -/
theorem pathEvaluation_app_ne_zero :
    pathEvaluation.app 1 ≠ CategoryTheory.CartesianMonoidalCategory.toUnit _ ≫
      SimplicialPowerFunctor.sphereSpectrum.base 1 :=
  SimplicialPowerFunctor.evalMap_interval_ne_zero

section

open Simplicial Opposite CartesianMonoidalCategory

/-- The fundamental loop of `S¹` as a degenerate `1`-simplex of `Map_{S∗}(S¹, S¹)`. -/
noncomputable def fundLoopSimplexOne :
    (PointedSSet.mappingSpaceObj PointedSSet.circle
      (SimplicialPowerFunctor.levelPt SimplicialPowerFunctor.sphereSpectrum 1)).obj (op ⦋1⦌) :=
  ⟨fst _ _ ≫ SimplicialPowerFunctor.fundLoop, by
    change PointedSSet.circle.hom ▷ _ ≫ fst _ _ ≫ SimplicialPowerFunctor.fundLoop =
      toUnit _ ≫ SimplicialPowerFunctor.sphereSpectrum.base 1
    rw [whiskerRight_fst_assoc]
    have h : Limits.pushout.inr _ _ ≫ SimplicialPowerFunctor.fundLoop =
        SimplicialPowerFunctor.sphereSpectrum.base 1 :=
      Limits.pushout.inr_desc _ _ _
    exact (congrArg (fst _ _ ≫ ·) h).trans
      (congrArg (· ≫ SimplicialPowerFunctor.sphereSpectrum.base 1) (toUnit_unique _ _))⟩

/-- The enrichment of the loop functor is not trivial at the term: `Ω` sends the `1`-simplex
`σ₁ : S¹ × Δ[1] → S²` of `Map_{S∗}(S¹, S²)` to a `1`-simplex of `Map_{S∗}(ΩS¹, ΩS²)` that is not
the basepoint (on the degenerate fundamental loop and the interior `1`-simplex of `Δ[1]` it takes
the value `σ₁(ι, ι)`, an interior simplex of `S²`). -/
theorem loopSFunctor_map_structureSimplex_ne_base :
    (loopSFunctor.map _ _).right.app _ (SimplicialPowerFunctor.sphereSpectrum.structureSimplex 1) ≠
      (PointedSSet.mappingSpace _ _).hom.app _ PUnit.unit := by
  intro h
  have e := congrArg (fun f : (PointedSSet.mappingSpaceObj
      (loopSFunctor.toFunctor.obj (SimplicialPowerFunctor.sphereSpectrum.level 1))
      (loopSFunctor.toFunctor.obj (SimplicialPowerFunctor.sphereSpectrum.level (1 + 1)))).obj
        (op ⦋1⦌) =>
    ((f.1.app (op ⦋1⦌) (fundLoopSimplexOne, SimplicialPowerFunctor.idSimplex) :
      (PointedSSet.mappingSpaceObj PointedSSet.circle
        (SimplicialPowerFunctor.sphereSpectrum.level (1 + 1))).obj (op ⦋1⦌))).1.app (op ⦋1⦌)
      ((Limits.pushout.inl _ _ : _ ⟶ PointedSSet.circle.{0}.right).app _
        SimplicialPowerFunctor.idSimplex, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋1⦌)))) h
  have h2 : Limits.pushout.inl _ _ ≫ SimplicialPowerFunctor.fundLoop =
      SSet.yonedaEquiv.symm SimplicialPowerFunctor.fundSimplex :=
    Limits.pushout.inl_desc _ _ _
  have h3 : (Limits.pushout.inl _ _ ≫ SimplicialPowerFunctor.fundLoop).app (op ⦋1⦌)
      SimplicialPowerFunctor.idSimplex = SimplicialPowerFunctor.fundSimplex := by
    rw [h2]
    exact SimplicialPowerFunctor.yonedaEquiv_symm_fundSimplex
  change (SimplicialPowerFunctor.sphereσ 1).app (op ⦋1⦌)
    ((Limits.pushout.inl _ _ ≫ SimplicialPowerFunctor.fundLoop).app (op ⦋1⦌)
      SimplicialPowerFunctor.idSimplex,
      (SSet.yonedaEquiv.symm SimplicialPowerFunctor.idSimplex).app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋1⦌)))) = none at e
  rw [h3, SimplicialPowerFunctor.yonedaEquiv_symm_app_self] at e
  change SimplicialPowerFunctor.normalize
    (Fin.snoc (α := fun _ => _) (fun _ => SimplicialPowerFunctor.idSimplex)
      SimplicialPowerFunctor.idSimplex) = none at e
  rw [SimplicialPowerFunctor.normalize, dif_pos] at e
  · exact Option.some_ne_none _ e
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact SimplicialPowerFunctor.idSimplex_interior
    · rw [Fin.snoc_castSucc]
      exact SimplicialPowerFunctor.idSimplex_interior

/-- The structure-map clause of the prolongation is not idle at the term: the structure map
`σ₁ : (Ω𝕊)₁ × Δ[1] → (Ω𝕊)₂` of the loop spectrum is not the zero map (on the degenerate
fundamental loop and the interior `1`-simplex of `Δ[1]` it gives a loop through an interior simplex
of `S²`). -/
theorem sphereLoopProlongation_σ_ne_zero :
    sphereLoopProlongation.spectrum.σ 1 ≠
      toUnit _ ≫ sphereLoopProlongation.spectrum.base (1 + 1) := by
  intro h
  have e := congrArg (fun f =>
    ((f.app (op ⦋1⦌) (fundLoopSimplexOne, SimplicialPowerFunctor.idSimplex) :
      (PointedSSet.mappingSpaceObj PointedSSet.circle
        (SimplicialPowerFunctor.sphereSpectrum.level (1 + 1))).obj (op ⦋1⦌))).1.app (op ⦋1⦌)
      ((Limits.pushout.inl _ _ : _ ⟶ PointedSSet.circle.{0}.right).app _
        SimplicialPowerFunctor.idSimplex, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋1⦌)))) h
  have h2 : Limits.pushout.inl _ _ ≫ SimplicialPowerFunctor.fundLoop =
      SSet.yonedaEquiv.symm SimplicialPowerFunctor.fundSimplex :=
    Limits.pushout.inl_desc _ _ _
  have h3 : (Limits.pushout.inl _ _ ≫ SimplicialPowerFunctor.fundLoop).app (op ⦋1⦌)
      SimplicialPowerFunctor.idSimplex = SimplicialPowerFunctor.fundSimplex := by
    rw [h2]
    exact SimplicialPowerFunctor.yonedaEquiv_symm_fundSimplex
  change (SimplicialPowerFunctor.sphereσ 1).app (op ⦋1⦌)
    ((Limits.pushout.inl _ _ ≫ SimplicialPowerFunctor.fundLoop).app (op ⦋1⦌)
      SimplicialPowerFunctor.idSimplex,
      (SSet.yonedaEquiv.symm SimplicialPowerFunctor.idSimplex).app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋1⦌)))) = none at e
  rw [h3, SimplicialPowerFunctor.yonedaEquiv_symm_app_self] at e
  change SimplicialPowerFunctor.normalize
    (Fin.snoc (α := fun _ => _) (fun _ => SimplicialPowerFunctor.idSimplex)
      SimplicialPowerFunctor.idSimplex) = none at e
  rw [SimplicialPowerFunctor.normalize, dif_pos] at e
  · exact Option.some_ne_none _ e
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact SimplicialPowerFunctor.idSimplex_interior
    · rw [Fin.snoc_castSucc]
      exact SimplicialPowerFunctor.idSimplex_interior

/-- The meet `Δ[1] × Δ[1] → Δ[1]`, `(c, s) ↦ min(c, s)` on vertices. -/
noncomputable def intervalMin : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[1] where
  app _ := ↾fun p => SSet.stdSimplex.objMk
    (SSet.stdSimplex.asOrderHom p.1 ⊓ SSet.stdSimplex.asOrderHom p.2)
  naturality _ _ _ := rfl

/-- The meet of the vertex `0` with any simplex of `Δ[1]` lies on `∂Δ[1]` (it misses the
vertex `1`). -/
theorem intervalMin_zero_boundary (j : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{0}).obj j) :
    SimplicialPowerFunctor.Interior j
      (intervalMin.app j ((SimplicialPowerFunctor.interval.hom).app j PUnit.unit, s)) →
      False := by
  obtain ⟨⟨d⟩⟩ := j
  intro h
  apply h
  rw [SSet.mem_boundary_iff_notMem_range]
  refine ⟨1, fun ⟨i, hi⟩ => ?_⟩
  change (0 : Fin 2) ⊓ _ = 1 at hi
  exact (lt_of_le_of_lt inf_le_left (by decide : (0 : Fin 2) < 1)).ne hi

/-- A `1`-simplex of `Map_{S∗}(Δ[1], S¹)`: the meet `(c, s) ↦ min(c, s)` followed by the
fundamental simplex of `S¹`. It is based (at `c = 0` the meet lies on `∂Δ[1]`), and at `c = 1` it
is the fundamental simplex. -/
noncomputable def minPathSimplex :
    (PointedSSet.mappingSpaceObj SimplicialPowerFunctor.interval
      (SimplicialPowerFunctor.levelPt SimplicialPowerFunctor.sphereSpectrum 1)).obj (op ⦋1⦌) :=
  ⟨intervalMin ≫ SSet.yonedaEquiv.symm SimplicialPowerFunctor.fundSimplex, by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun p => ?_)
    change SimplicialPowerFunctor.normalize (fun _ => (Δ[1] : SSet.{0}).map
      (SSet.stdSimplex.objEquiv (intervalMin.app j
        ((SimplicialPowerFunctor.interval.hom).app j PUnit.unit, p.2))).op
          SimplicialPowerFunctor.idSimplex) = none
    rw [SimplicialPowerFunctor.normalize, dif_neg]
    intro h
    exact intervalMin_zero_boundary j p.2 (h 0)⟩

/-- The start of the evaluation homotopy through the face map of the mapping space: the face
`d₁` (restriction to the vertex `0` of `Δ[1]`) of `pathEvaluation` is the basepoint (the zero map)
of `Map_{Sp^Σ}(𝕊^{Δ[1]}, 𝕊)`. -/
theorem pathEvaluation_start_face :
    (SSet.SymmetricSpectrum.mappingSpaceObj
      (SimplicialPowerFunctor.powerSpectrum SimplicialPowerFunctor.sphereSpectrum
        SimplicialPowerFunctor.interval) SimplicialPowerFunctor.sphereSpectrum).map
          (SimplexCategory.δ 1).op pathEvaluation =
      (SSet.SymmetricSpectrum.mappingSpace
        (SimplicialPowerFunctor.powerSpectrum SimplicialPowerFunctor.sphereSpectrum
          SimplicialPowerFunctor.interval) SimplicialPowerFunctor.sphereSpectrum).hom.app _
            PUnit.unit := by
  refine SSet.SymmetricSpectrum.HalfSmashHom.ext (funext fun n => ?_)
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨⟨d⟩⟩ := m
  have hv : (SSet.stdSimplex.map (SimplexCategory.δ 1)).app (op ⦋d⦌) p.2 =
      (SimplicialPowerFunctor.interval.hom).app (op ⦋d⦌) PUnit.unit :=
    SSet.stdSimplex.ext _ _ fun i => by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (p.2 i) = 0
      rw [show p.2 i = 0 from Fin.fin_one_eq_zero _]
      rfl
  change (SimplicialPowerFunctor.evalMap SimplicialPowerFunctor.interval
    (SimplicialPowerFunctor.levelPt SimplicialPowerFunctor.sphereSpectrum n)).app (op ⦋d⦌)
      (p.1, (SSet.stdSimplex.map (SimplexCategory.δ 1)).app (op ⦋d⦌) p.2) = _
  rw [hv]
  exact congrArg (fun f => f.app (op ⦋d⦌) (p.1, PUnit.unit))
    (SimplicialPowerFunctor.evalMap_basepoint _ _ n)

/-- The other end of the evaluation homotopy is not the zero map: the face `d₀` (restriction to
the vertex `1` of `Δ[1]`) of `pathEvaluation` is not the basepoint in level `1`, since it sends
`minPathSimplex` to the fundamental simplex of `S¹`. So the term is a homotopy from the zero map
to a map that is not zero. -/
theorem pathEvaluation_end_ne_zero :
    ((SSet.SymmetricSpectrum.mappingSpaceObj
      (SimplicialPowerFunctor.powerSpectrum SimplicialPowerFunctor.sphereSpectrum
        SimplicialPowerFunctor.interval) SimplicialPowerFunctor.sphereSpectrum).map
          (SimplexCategory.δ 0).op pathEvaluation).app 1 ≠
      toUnit _ ≫ SimplicialPowerFunctor.sphereSpectrum.base 1 := by
  intro h
  have e := congrArg (fun f => f.app (op ⦋1⦌) (minPathSimplex, SSet.stdSimplex.const 0 0 _)) h
  have hm : intervalMin.app (op ⦋1⦌)
      ((SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ (SSet.stdSimplex.const 0 0 _),
        SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋1⦌))) = SimplicialPowerFunctor.idSimplex := by
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change (1 : Fin 2) ⊓ i = i
    exact inf_of_le_right (Fin.le_last i)
  change (SSet.yonedaEquiv.symm SimplicialPowerFunctor.fundSimplex).app (op ⦋1⦌)
    (intervalMin.app (op ⦋1⦌)
      ((SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ (SSet.stdSimplex.const 0 0 _),
        SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋1⦌)))) = none at e
  rw [hm, SimplicialPowerFunctor.yonedaEquiv_symm_fundSimplex] at e
  exact Option.some_ne_none _ e

end

end SimplicialEnrichment.Sanity

