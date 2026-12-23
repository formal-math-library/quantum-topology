import Canon.Lemmas.SharedLemmasB.BordismTuples
import Canon.Lemmas.AdditionalLemmas.PBordSegal.KanReplacement
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SequentialPullback

/-!
# The n-fold Segal space of bordisms embedded in `ℝ^∞`

The families of bordisms embedded in `ℝ^∞ × ℝ^d` are the colimit of the families embedded in
`ℝ^r × ℝ^d`. So their levelwise Kan replacements are n-fold Segal spaces as well.

## Main definitions

* `AdditionalLemmas.PBordSegal.stableCocone n d`: the colimit.

## Main results

* `AdditionalLemmas.PBordSegal.isNFoldSegal_of_isWeakEquivalence_pBord`: the Kan replacements.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Limits SharedLemmasB

namespace AdditionalLemmas.PBordSegal

variable {n d : ℕ}

/-- A family of bordisms embedded in `ℝ^r × ℝ^d` as one embedded in `ℝ^∞ × ℝ^d`. -/
def toPBord (r n d : ℕ) : PBordV r n d ⟶ PBord n d where
  app K :=
    { app := fun L => TypeCat.ofHom fun σ => ⟨(σ.I, Total.toInf '' σ.M), r, σ, rfl, rfl⟩
      naturality := fun L L' m => by
        ext σ : 3
        exact Subtype.ext (Prod.ext rfl (Total.toInf_image_preimage_map m.unop.toOrderHom σ.M)) }
  naturality K K' g := by
    ext L σ : 4
    exact Subtype.ext (Prod.ext rfl (Total.toInf_image_inter σ.M _))

/-- The families of bordisms embedded in `ℝ^∞ × ℝ^d` beneath the sequence of those embedded in
`ℝ^r × ℝ^d`. -/
def stableCocone (n d : ℕ) : Cocone (Functor.ofSequence fun r => ambientStep r n d) where
  pt := PBord n d
  ι := NatTrans.ofSequence (fun r => toPBord r n d) fun r => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    refine Eq.trans ?_ (Category.comp_id _).symm
    ext K L σ : 6
    exact Subtype.ext (Prod.ext rfl (PBordSimplex.toInf_image_stabilize σ))

/-- The families of bordisms embedded in `ℝ^∞ × ℝ^d` are the colimit. -/
theorem nonempty_isColimit_stableCocone (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Nonempty (IsColimit (((evaluation _ _).obj K).mapCocone (stableCocone n d))) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun L =>
    Types.FilteredColimit.isColimitOf' _ _ (fun p => ?_) fun r σ τ h => ⟨r, 𝟙 r, congrArg _ ?_⟩⟩
  · obtain ⟨r, σ, hI, hM⟩ := p.2
    exact ⟨r, σ, Subtype.ext (Prod.ext hI.symm hM.symm)⟩
  · have h' := congrArg Subtype.val h
    exact PBordSimplex.ext (congrArg Prod.fst h')
      (Set.image_injective.2 Total.toInf_injective (congrArg Prod.snd h'))

variable {S : ℕ ⥤ NUpleSimplicialSpace.{0} d} {c : Cocone S}
  (hc : ∀ K, Nonempty (IsColimit (((evaluation _ _).obj K).mapCocone c)))

include hc

/-- A square that is a homotopy pullback for the entries of a sequence is one for its colimit. -/
theorem isHomotopyPullback_map_of_isColimit {K K₁ K₂ K₀ : (Fin d → SimplexCategory)ᵒᵖ}
    {g₁ : K ⟶ K₁} {g₂ : K ⟶ K₂} {c₁ : K₁ ⟶ K₀} {c₂ : K₂ ⟶ K₀}
    (h : ∀ r, IsHomotopyPullback ((S.obj r).map g₁) ((S.obj r).map g₂) ((S.obj r).map c₁)
      ((S.obj r).map c₂)) :
    IsHomotopyPullback (c.pt.map g₁) (c.pt.map g₂) (c.pt.map c₁) (c.pt.map c₂) :=
  isHomotopyPullback_of_isColimit (a := Functor.whiskerLeft S ((evaluation _ _).map g₁))
    (b := Functor.whiskerLeft S ((evaluation _ _).map g₂))
    (f := Functor.whiskerLeft S ((evaluation _ _).map c₁))
    (g := Functor.whiskerLeft S ((evaluation _ _).map c₂)) h (hc K).some (hc K₁).some (hc K₂).some
    (hc K₀).some (fun r => ((c.ι.app r).naturality g₁).symm)
    (fun r => ((c.ι.app r).naturality g₂).symm) (fun r => ((c.ι.app r).naturality c₁).symm)
    fun r => ((c.ι.app r).naturality c₂).symm

/-- A structure map that is a weak equivalence for the entries of a sequence is one for its
colimit. -/
theorem isWeakEquivalence_map_of_isColimit {K K' : (Fin d → SimplexCategory)ᵒᵖ} {g : K ⟶ K'}
    (h : ∀ r, IsWeakEquivalence ((S.obj r).map g)) : IsWeakEquivalence (c.pt.map g) :=
  CobordismProgram.isWeakEquivalence_of_isColimit
    (Functor.whiskerLeft S ((evaluation _ _).map g)) h (hc K).some (hc K').some _
    fun r => ((c.ι.app r).naturality g).symm

omit hc

/-- **Every levelwise Kan replacement of the smooth families of bordisms** embedded in
`ℝ^∞ × ℝ^d` is a `d`-fold Segal space. -/
theorem isNFoldSegal_of_isWeakEquivalence_pBord {R : NUpleSimplicialSpace.{0} d}
    {φ : PBord n d ⟶ R} (hφ : ∀ K, IsWeakEquivalence (φ.app K))
    (hR : ∀ K, SSet.KanComplex (R.obj K)) : IsNFoldSegal R :=
  isNFoldSegal_of_squares hφ hR
    (fun i k m => isHomotopyPullback_map_of_isColimit nonempty_isColimit_stableCocone fun r =>
      isHomotopyPullback_row r n i k m)
    fun i k K => isWeakEquivalence_map_of_isColimit nonempty_isColimit_stableCocone fun r =>
      isEssentiallyConstant_freeze (r := r) i k K

end AdditionalLemmas.PBordSegal
