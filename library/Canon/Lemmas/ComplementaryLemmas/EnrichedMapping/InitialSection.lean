import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.KanComplex
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Sections that are free on their value at one object

Let `p : N ⟶ B` be an inner fibration and `I : A ⟶ N` a map that sends every edge to a coCartesian
edge, and let `a` be initial in `A`.  If the boundaries that start at `I a` can be filled in the
fibre over the image of `a`, then `I` is initial among the maps over `B` (compare Lurie, *Higher
topos theory*, Proposition 4.3.2.15).  So the unit algebra of a monoidal
infinity-category is initial among the sections, as the fibre over `[0]` is contractible.

## Main results

* `ComplementaryLemmas.isStronglyInitial_vertexOfMap`: such a map is initial.
* `ComplementaryLemmas.ClassifiesTransformations.trivialFibrations`: the transformations from it into a
  family of maps form a trivial fibration over the parameters.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  Opposite

noncomputable section

namespace ComplementaryLemmas

variable {A B K M N : SSet.{u}} {p : N ⟶ B}

/-- A map over the base that sends every edge to a coCartesian edge is initial among the maps over
the base, if its source has an initial vertex `a` and the boundaries that start at its value at `a`
can be filled in the fibre. -/
theorem isStronglyInitial_vertexOfMap [InnerFibration p] {g : A ⟶ B} (I : A ⟶ N) (hg : I ≫ p = g)
    {a : A _⦋0⦌} (ha : IsStronglyInitial a) (hI : ∀ e : A _⦋1⦌, IsCoCartesianEdge p (I.app _ e))
    (hfill : ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ N), σ ≫ p = SSet.const (p.app _ (I.app _ a)) →
      σ.app _ (boundaryVertex n 0) = I.app _ a →
        ∃ τ : Δ[n + 1] ⟶ N, ∂Δ[n + 1].ι ≫ τ = σ ∧ τ ≫ p = SSet.const (p.app _ (I.app _ a))) :
    IsStronglyInitial (vertexOfMap I hg) := by
  subst hg
  obtain ⟨D, hD₀, hD₁, hDa⟩ := ha.exists_contraction
  let d : Δ[1] ⊗ A ⟶ A := (β_ Δ[1] A).hom ≫ D
  have hd₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ d = 𝟙 A := hD₁
  have hd₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ d = SSet.const a := hD₀
  have hda : lift (𝟙 Δ[1]) (SSet.const a) ≫ d = SSet.const a := hDa
  intro n σ hσ
  let P : A ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ N := A ◁ σ ≫ mapOver.ev (I ≫ p) p
  have hPp : P ≫ p = fst _ _ ≫ I ≫ p := by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  have hP₀ : lift (𝟙 A) (SSet.const (boundaryVertex n 0)) ≫ P = I := by
    rw [lift_whiskerLeft_assoc, const_comp, hσ, ← comp_const (stdSimplex.isTerminalObj₀.from A),
      ← yonedaEquiv_symm_zero, ← lift_whiskerLeft_assoc, mapOver.whiskerLeft_yonedaEquiv_symm_ev,
      lift_fst_assoc, Category.id_comp]
  obtain ⟨τ, hτ, hτp⟩ := hfill n (lift (SSet.const a) (𝟙 _) ≫ P) (by
    rw [Category.assoc, hPp, lift_fst_assoc, const_comp, NatTrans.comp_app_apply]) (by
    refine Eq.trans ?_ (congrArg (fun φ : A ⟶ N => φ.app _ a) hP₀)
    exact congrArg (P.app _) (Prod.ext (const_app_zero a (boundaryVertex n 0))
      (const_app_zero (boundaryVertex n 0) a).symm))
  let Q : A.Subcomplex := Subcomplex.range (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
  have hQ : Q.ι = SSet.const a := by
    ext k ⟨_, t, rfl⟩
    rfl
  have hf : Q.ι ▷ (∂Δ[n + 1] : SSet.{u}) ≫ P = (Q : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ snd _ _ ≫ τ := by
    rw [whiskerLeft_snd_assoc, hτ, hQ, ← Category.assoc (snd _ _)]
    exact congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const])
      (by simp))
  let w := (Subcomplex.unionProd.isPushout Q
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).desc P (snd _ _ ≫ τ) hf
  have hw : Subcomplex.unionProd.ι₁ Q ∂Δ[n + 1] ≫ w = P := IsPushout.inl_desc _ _ _ _
  have hw' : Subcomplex.unionProd.ι₂ Q ∂Δ[n + 1] ≫ w = snd _ _ ≫ τ := IsPushout.inr_desc _ _ _ _
  obtain ⟨F, hF, hFp⟩ := Monadicity.exists_extension_of_deformation (p := p) Q d hd₁
    (by
      rintro k _ ⟨y, rfl⟩
      rw [hd₀]
      exact ⟨stdSimplex.isTerminalObj₀.from A |>.app k y, rfl⟩)
    (by
      rintro k t _ ⟨y, rfl⟩
      exact ⟨y, (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ A => φ.app k t) hda).symm⟩)
    n w (fst _ _ ≫ I ≫ p) (by
      refine (Subcomplex.unionProd.isPushout Q
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).hom_ext ?_ ?_
      · rw [reassoc_of% hw, hPp, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
      · rw [reassoc_of% hw', hτp, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc,
          hQ, const_comp, comp_const, comp_const]
        rfl)
    (fun k => by
      rw [hw, show lift (lift (𝟙 Δ[1]) (SSet.const k) ≫ d) (SSet.const (boundaryVertex n 0)) =
        (lift (𝟙 Δ[1]) (SSet.const k) ≫ d) ≫ lift (𝟙 _) (SSet.const (boundaryVertex n 0)) by
          rw [comp_lift, Category.comp_id, comp_const], Category.assoc, hP₀, Category.assoc]
      exact hI (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ d)))
  refine ⟨mapOver.curry _ p F hFp, mapOver.hom_ext _ _ ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
    ← Subcomplex.unionProd.ι₁_ι Q, Category.assoc, hF, hw]

/-- The transformations from an initial map over the base into a family of maps form a trivial
fibration over the parameters of the family. -/
theorem ClassifiesTransformations.trivialFibrations {g : A ⟶ B} {c : A ⟶ N} {d : A ⊗ K ⟶ N}
    {π : M ⟶ K} {t : (A ⊗ M) ⊗ Δ[1] ⟶ N} (h : ClassifiesTransformations g p c d π t)
    (hc : c ≫ p = g) (hd : d ≫ p = fst A K ≫ g) (hi : IsStronglyInitial (vertexOfMap c hc)) :
    SSet.trivialFibrations π := by
  obtain ⟨φ, hφ, hφπ⟩ := h.exists_isIso hc hd
  rw [← hφπ]
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u}).rlp _ _
    (MorphismProperty.of_isIso _ φ) (underObjects.trivialFibrations_base_along _ hi)

end ComplementaryLemmas
