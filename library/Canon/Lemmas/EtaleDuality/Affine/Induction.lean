import Canon.Lemmas.EtaleDuality.Affine.Coordinates
import Canon.Lemmas.EtaleDuality.Affine.FiniteComplement
import Canon.Lemmas.EtaleDuality.ConstantSheaf
import Canon.Lemmas.EtaleDuality.Noetherian.Functors
import Canon.Lemmas.EtaleDuality.Recollement

/-!
# Induction for constructible complexes on affine spaces

A local property of complexes of étale sheaves holds for all constructible complexes on affine
spaces over an infinite field if it holds for constant sheaves and can be lifted along projective
lines. In the induction on the dimension, a noetherian sheaf on an affine space is locally constant
outside a hypersurface. In suitable coordinates the hypersurface is finite over an affine space of
one dimension less.

## Main results

* `EtaleDuality.EtaleComplex.isConstructible_le_of_projectiveLine`: the principle of induction.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedCategory Polynomial
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {V W X : Scheme.{u}}

/-- The extension by zero from an open subscheme restricts to the given complex. -/
instance (j : V ⟶ X) [IsOpenImmersion j] : IsIso (shriekPullAdj κ j).unit := by
  have h := (Adjunction.Triple.mk (shriekPullAdj κ j) (pullPushAdj κ j)).fullyFaithfulEquiv.symm
    (.ofFullyFaithful (push κ j))
  have := h.full
  have := h.faithful
  infer_instance

variable [Finite κ] {F : Type u} [Field F]
  {P : ∀ {X : Scheme.{u}}, (X ⟶ Spec (.of F)) → ObjectProperty (EtaleComplex κ X)}
  [∀ {X : Scheme.{u}} (s : X ⟶ Spec (.of F)), (P s).IsClosedUnderIsomorphisms]
  (h_pull : ∀ {U X : Scheme.{u}} [IsNoetherian U] [IsNoetherian X] (s : X ⟶ Spec (.of F))
    (u : U ⟶ X) [Etale u] (K : EtaleComplex κ X), P s K → P (u ≫ s) ((pull κ u).obj K))
  (h_descent : ∀ {U X : Scheme.{u}} [IsNoetherian U] [IsNoetherian X] (s : X ⟶ Spec (.of F))
    (u : U ⟶ X) [Etale u] [Surjective u] (K : EtaleComplex κ X), IsConstructible K →
      P (u ≫ s) ((pull κ u).obj K) → P s K)

include h_descent in
/-- If a complex is constant on an étale scheme, then its restrictions to the image of this scheme
have every local property that constant sheaves have. -/
theorem prop_pull_of_iso_constantSheaf [IsNoetherian X] (s : X ⟶ Spec (.of F))
    {K : EtaleComplex κ X} (hK : IsConstructible K) [CompactSpace W] (w : W ⟶ X) [Etale w]
    {M : ModuleCat.{u} κ} (e : (pull κ w).obj K ≅
      (Plus.singleFunctor _ 0).obj ((constantSheaf W.smallEtaleTopology _).obj M))
    [IsNoetherian V] (v : V ⟶ X) (hv : Set.range v ⊆ Set.range w)
    (hM : IsNoetherian (pullback w v) → P ((pullback.fst w v ≫ w) ≫ s)
      ((Plus.singleFunctor _ 0).obj ((constantSheaf _ _).obj M))) :
    P (v ≫ s) ((pull κ v).obj K) := by
  let p₁ : pullback w v ⟶ W := pullback.fst _ _
  let p₂ : pullback w v ⟶ V := pullback.snd _ _
  have : Surjective p₂ := ⟨fun x ↦ by
    obtain ⟨y, hy⟩ := hv ⟨x, rfl⟩
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    exact ⟨z, hz⟩⟩
  have : IsLocallyNoetherian (pullback w v) := LocallyOfFiniteType.isLocallyNoetherian p₂
  have : CompactSpace ↥(pullback w v) := QuasiCompact.compactSpace_of_compactSpace p₂
  have : IsNoetherian (pullback w v) := ⟨⟩
  have hs : (p₁ ≫ w) ≫ s = p₂ ≫ v ≫ s := by rw [pullback.condition, Category.assoc]
  exact h_descent _ p₂ _ (hK.pull v) ((P _).prop_of_iso
    ((Plus.singleFunctor _ 0).mapIso ((EtaleSheaf.pullConstantIso κ p₁).symm.app M) ≪≫
      (pullSingleIso κ p₁ 0).symm.app _ ≪≫ (pull κ p₁).mapIso e.symm ≪≫
      (pullComp rfl).symm.app _ ≪≫ (pullComp pullback.condition.symm).app _) (hs ▸ hM ‹_›))

variable (h_constant : ∀ {X : Scheme.{u}} [IsNoetherian X] {d : ℕ}
    (x : X ⟶ Spec (.of (MvPolynomial (Fin d) F))) [Etale x] (M : ModuleCat.{u} κ) [Finite M],
      P (x ≫ Spec.map (CommRingCat.ofHom (algebraMap F _)))
        ((Plus.singleFunctor _ 0).obj ((constantSheaf X.smallEtaleTopology _).obj M)))
  (h_line : ∀ {Z U T Y : Scheme.{u}} [IsNoetherian Y] (s : Y ⟶ Spec (.of F)) {f : T ⟶ Y}
    (_ : ProjectiveLine f) (i : Z ⟶ T) [IsClosedImmersion i] [IsFinite (i ≫ f)] (j : U ⟶ T)
    [IsOpenImmersion j], IsCompl (Set.range i) (Set.range j) → IsConstructible ≤ P s →
      ∀ K : EtaleComplex κ T, IsConstructible K → P (j ≫ f ≫ s) ((pull κ j).obj K) → P (f ≫ s) K)

include h_pull h_line in
/-- A constructible complex on an affine line has the property if it does so outside the zero set of
a monic polynomial. -/
theorem prop_of_monic {A : Type u} [CommRing A] [IsNoetherianRing A]
    (s : Spec (.of A) ⟶ Spec (.of F)) (hA : IsConstructible ≤ P s) {p : A[X]}
    (hp : p.Monic) {K : EtaleComplex κ (Spec (.of A[X]))} (hK : IsConstructible K)
    (v : V ⟶ Spec (.of A[X])) [IsOpenImmersion v] (hv : Set.range v = {x | p ∉ x.asIdeal})
    (hVK : P (v ≫ Spec.map (CommRingCat.ofHom C) ≫ s) ((pull κ v).obj K)) :
    P (Spec.map (CommRingCat.ofHom C) ≫ s) K := by
  obtain ⟨T, f, ⟨L⟩⟩ := exists_projectiveLine (Spec (.of A))
  obtain ⟨Z, i, _, _, hc⟩ := exists_isFinite_of_monic L hp
  have := L.isProper
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian T := ⟨⟩
  let u := polynomialChart L
  let e : K ≅ (pull κ u).obj ((shriek κ u).obj K) := asIso ((shriekPullAdj κ u).unit.app K)
  have hvu : Set.range (v ≫ u) = u '' {x | p ∉ x.asIdeal} := by
    rw [← hv, ← Set.range_comp]
    rfl
  have hs : Spec.map (CommRingCat.ofHom C) ≫ s = u ≫ f ≫ s := by
    rw [← polynomialChart_comp L, Category.assoc]
  rw [hs] at hVK ⊢
  rw [← Category.assoc] at hVK
  exact (P _).prop_of_iso e.symm (h_pull _ u _ (h_line s L i (v ≫ u) (hvu ▸ hc) hA _ (hK.shriek u)
    ((P _).prop_of_iso ((pull κ v).mapIso e ≪≫ (pullComp rfl).symm.app _) hVK)))

include h_pull h_descent h_constant h_line in
/-- **Induction on the dimension**: a local property of complexes of étale sheaves on schemes over a
field holds for all constructible complexes on affine spaces if it holds for constant sheaves and
can be lifted along projective lines. -/
theorem isConstructible_le_of_projectiveLine
    [∀ {X : Scheme.{u}} (s : X ⟶ Spec (.of F)), (P s).IsTriangulated] [Infinite F] (d : ℕ) :
    IsConstructible ≤
      P (Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin d) F)))) := by
  induction d with
  | zero =>
    refine fun K hK ↦ hK.prop fun G hG ↦ ?_
    have : IsNoetherianObject G := ⟨hG⟩
    obtain ⟨W, w, _, _, _, M, _, ⟨e⟩⟩ := exists_pull_single_iso_constantSheaf G
    have : Subsingleton (PrimeSpectrum (MvPolynomial (Fin 0) F)) :=
      (PrimeSpectrum.comapEquiv (MvPolynomial.isEmptyAlgEquiv F (Fin 0)).toRingEquiv).subsingleton
    have : Surjective w := ⟨fun x ↦ ⟨Classical.arbitrary W, Subsingleton.elim
      (α := PrimeSpectrum (MvPolynomial (Fin 0) F)) _ _⟩⟩
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian w
    have : IsNoetherian W := ⟨⟩
    exact h_descent _ w _ (isConstructible_single hG 0)
      ((P _).prop_of_iso e.symm (h_constant w M))
  | succ d ih =>
    refine fun K hK ↦ hK.prop fun G hG ↦ ?_
    have : IsNoetherianObject G := ⟨hG⟩
    obtain ⟨W, w, _, _, _, M, _, ⟨e⟩⟩ := exists_pull_single_iso_constantSheaf G
    obtain ⟨φ, p, hp, hw⟩ := exists_monic_of_isClosed w.isOpenMap.isOpen_range.isClosed_compl
      (Set.compl_ne_univ.2 (Set.range_nonempty w))
    let ε : Spec (.of (MvPolynomial (Fin d) F)[X]) ⟶ Spec (.of (MvPolynomial (Fin (d + 1)) F)) :=
      Spec.map φ.toRingEquiv.toCommRingCatIso.hom
    let v : Spec (.of (Localization.Away p)) ⟶ Spec (.of (MvPolynomial (Fin d) F)[X]) :=
      Spec.map (CommRingCat.ofHom (algebraMap _ _))
    have hv : Set.range v = {x | p ∉ x.asIdeal} :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away p) p
    have hε : ε ≫ Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin (d + 1)) F))) =
        Spec.map (CommRingCat.ofHom C) ≫
          Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin d) F))) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg _ (CommRingCat.hom_ext (RingHom.ext φ.commutes))
    have hG' := isConstructible_single hG 0
    have hVG := prop_pull_of_iso_constantSheaf h_descent _ hG' w e (v ≫ ε) (by
      rintro _ ⟨x, rfl⟩
      by_contra h
      have h₁ : φ.symm p ∈ ((v ≫ ε) x).asIdeal := hw h rfl
      have h₂ : φ (φ.symm p) ∈ (v x).asIdeal := h₁
      rw [φ.apply_symm_apply] at h₂
      exact hv.le ⟨x, rfl⟩ h₂) fun _ ↦ h_constant (pullback.fst w (v ≫ ε) ≫ w) M
    rw [Category.assoc, hε] at hVG
    exact h_descent _ ε _ hG' (hε ▸ prop_of_monic h_pull h_line _ ih hp (hG'.pull ε) v hv
      ((P _).prop_of_iso ((pullComp rfl).app _) hVG))

end EtaleDuality.EtaleComplex
