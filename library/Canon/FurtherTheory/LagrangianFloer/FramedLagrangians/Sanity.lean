/-
Tests for the framed Lagrangians of a Heegaard splitting.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedIntersection
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedExistence
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LargerManifold.SpinIsomorphism
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Hausdorff
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Chart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.ChangeGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.TorusFamily
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Unique
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.FurtherNotions.TorusFactors

/-!
# Tests for the framed Lagrangians of a Heegaard splitting

Framed Lagrangians exist for all splittings, and the base point and the generators determine them.
The torus itself fixes the orientation of the generators.
Both Lagrangians are copies of `SL₂(ℂ)^g` with only one spin structure, and they meet in the
representation variety of the group of the manifold.  For the splitting of the three-sphere into two
solid tori there are equations for them, and a value of the symplectic form.
-/

noncomputable section

namespace FurtherTheory.LagrangianFloer.FramedLagrangiansSanity

open Set Topology FarTopology.SkeinFloer Manifold3 Module
open scoped Manifold ContDiff MatrixGroups

universe u

/-- The group of the closed surface of genus `g`, with its standard generators. -/
abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))

/-- A base point on a surface and standard generators of its group. -/
abbrev Framing {Y : Type u} [TopologicalSpace Y] (g : ℕ) (S : Set Y) : Type u :=
  Σ p : S, SurfaceGroup g ≃* FundamentalGroup S p

section Existence

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : IsHeegaardSplitting g U₀ U₁}

/-- The base point and the generators of framed Lagrangians. -/
abbrev framing (L : FramedLagrangians h) : Framing g (U₀ ∩ U₁) :=
  ⟨⟨L.basePoint, L.basePoint.2.1⟩, L.generators⟩

/-- Framed Lagrangians exist for every splitting, every base point and all standard generators. -/
theorem exists_framing_eq (h : IsHeegaardSplitting g U₀ U₁) (f : Framing g (U₀ ∩ U₁)) :
    ∃ L : FramedLagrangians h, framing L = f :=
  ⟨.ofGenerators h f.1 f.2, rfl⟩

/-- The three-sphere has splittings of every genus with framed Lagrangians. -/
theorem exists_sphere (g : ℕ) :
    ∃ (U₀ U₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (h : IsHeegaardSplitting g U₀ U₁), Nonempty (FramedLagrangians h) := by
  obtain ⟨U₀, U₁, h⟩ := exists_isHeegaardSplitting_sphere g
  obtain ⟨x, hx⟩ := h.inter_nonempty
  obtain ⟨σ⟩ := nonempty_generators h ⟨x, hx⟩
  exact ⟨U₀, U₁, h, ⟨.ofGenerators h ⟨x, hx⟩ σ⟩⟩

/-- The map `F` keeps the classes of the representations, the symplectic forms and both
Lagrangians. -/
def IsIdentification {L L' : FramedLagrangians h} (F : L.ambient → L'.ambient) : Prop :=
  (∀ ρ ρ', ρ.matrices = ρ'.matrices → F (L.classOf ρ) = L'.classOf ρ') ∧
  (∀ x (v w : TangentSpace 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) x),
    L'.form (F x) ![mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3))
        𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) F x v,
      mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) F x w] =
        L.form x ![v, w]) ∧
  F ⁻¹' L'.fst.carrier = L.fst.carrier ∧ F ⁻¹' L'.snd.carrier = L.snd.carrier

/-- **The base point and the generators determine the framed Lagrangians**, whatever the ball and
the last two generators are: two pairs with the same ones are identified by a symplectic
biholomorphic map. -/
theorem exists_diffeomorph {L L' : FramedLagrangians h} (hL : framing L = framing L') :
    ∃ F : L.ambient ≃ₘ^ω⟮𝓘(ℂ, Coord (g * 3) × Coord (g * 3)),
        𝓘(ℂ, Coord (g * 3) × Coord (g * 3))⟯ L'.ambient, IsIdentification F := by
  obtain ⟨F, hF, hF'⟩ := exists_diffeomorph_of_isTwistedCharacterVariety L.isTwistedCharacterVariety
    L'.isTwistedCharacterVariety
  have hρ : ∀ ρ : TwistedRep L.sumGenerators, ∃ ρ' : TwistedRep L'.sumGenerators,
      ρ.matrices = ρ'.matrices := fun ρ =>
    (exists_matrices_eq L'.sumGenerators ρ.matrices_mem).imp fun _ h => h.symm
  have hs : ∀ {ρ : TwistedRep L.sumGenerators} {ρ' : TwistedRep L'.sumGenerators},
      ρ.matrices = ρ'.matrices →
        ∀ s, ρ.1 (L.sumGenerators (.of s)) = ρ'.1 (L'.sumGenerators (.of s)) :=
    fun h s => Subtype.ext (congrFun h s)
  have key : ∀ (f f' : Framing g (U₀ ∩ U₁)), f = f' → ∀ x : Fin g ⊕ Fin g → SL(2, ℂ),
      ((∃ σ : FundamentalGroup U₀ ⟨f.1, f.1.2.1⟩ →* SL(2, ℂ), ∀ s,
        x s = σ (inclusionMap inter_subset_left f.1 (f.2 (.of s)))) ↔
      ∃ σ : FundamentalGroup U₀ ⟨f'.1, f'.1.2.1⟩ →* SL(2, ℂ), ∀ s,
        x s = σ (inclusionMap inter_subset_left f'.1 (f'.2 (.of s)))) ∧
      ((∃ σ : FundamentalGroup U₁ ⟨f.1, f.1.2.2⟩ →* SL(2, ℂ), ∀ s,
        x s = σ (inclusionMap inter_subset_right f.1 (f.2 (.of s)))) ↔
      ∃ σ : FundamentalGroup U₁ ⟨f'.1, f'.1.2.2⟩ →* SL(2, ℂ), ∀ s,
        x s = σ (inclusionMap inter_subset_right f'.1 (f'.2 (.of s)))) := by
    rintro f _ rfl x
    exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨F, hF, hF', Set.ext (L.isTwistedCharacterVariety.1.forall.2 fun ρ => ?_),
    Set.ext (L.isTwistedCharacterVariety.1.forall.2 fun ρ => ?_)⟩ <;> obtain ⟨ρ', h⟩ := hρ ρ
  · rw [mem_preimage, hF ρ ρ' h, L.classOf_mem_fst_iff, L'.classOf_mem_fst_iff]
    simp only [hs h]
    exact (key _ _ hL.symm _).1
  · rw [mem_preimage, hF ρ ρ' h, L.classOf_mem_snd_iff, L'.classOf_mem_snd_iff]
    simp only [hs h]
    exact (key _ _ hL.symm _).2

/-- The generators `e` of the punctured sum continue the generators `φ` of the surface, and the
product of their commutators is the loop around `w`. -/
def AreStandard (L : FramedLagrangians h)
    (φ : SurfaceGroup g ≃* FundamentalGroup ↥(U₀ ∩ U₁) ⟨L.basePoint, L.basePoint.2.1⟩)
    (e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup
      (TorusSum.part L.ball (U₀ ∩ U₁) {1 / 2}) (TorusSum.inclusion L.ball _ _ L.basePoint)) :
    Prop :=
  (∀ s : Fin g ⊕ Fin g, ∃ c : FundamentalGroup _ L.basePoint,
    inclusionMap sdiff_subset L.basePoint c = φ (.of s) ∧
    FundamentalGroup.map (TorusSum.inclusion L.ball _ _) L.basePoint c =
      e (.of (s.map Fin.castSucc Fin.castSucc))) ∧
  FundamentalGroup.RepresentsLoop (e (Surface.surfaceRelator (g + 1)))
    (TorusSum.meridian L.ball (U₀ ∩ U₁))

/-- **The generators do not matter**: the same two Lagrangians are framed Lagrangians for all
standard generators with the same loop around `w`. -/
theorem exists_toLagrangianPair_eq (L : FramedLagrangians h)
    (φ : SurfaceGroup g ≃* FundamentalGroup ↥(U₀ ∩ U₁) ⟨L.basePoint, L.basePoint.2.1⟩)
    (e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup
      (TorusSum.part L.ball (U₀ ∩ U₁) {1 / 2}) (TorusSum.inclusion L.ball _ _ L.basePoint))
    (he : AreStandard L φ e) :
    ∃ L' : FramedLagrangians h, L'.toLagrangianPair = L.toLagrangianPair ∧
      framing L' = ⟨_, φ⟩ := by
  have hc := L.sumGenerators_relator.isConj he.2
  have h1 : ∀ ρ : TwistedRep e, ρ.1 (L.sumGenerators (Surface.surfaceRelator (g + 1))) = -1 :=
    fun ρ => by
    obtain ⟨a, ha⟩ := isConj_iff.1 hc.symm
    rw [← ha, map_mul, map_mul, ρ.2, map_inv]
    simp
  exact ⟨{ L with
    generators := φ
    sumGenerators := e
    sumGenerators_castSucc := he.1
    sumGenerators_relator := he.2
    classOf := fun ρ => L.classOf ⟨ρ.1, h1 ρ⟩
    isTwistedCharacterVariety := L.isTwistedCharacterVariety.of_isConj hc fun ρ ρ' h =>
      congrArg L.classOf (Subtype.ext h)
    mem_fst_iff := fun ρ => L.mem_fst_iff ⟨ρ.1, h1 ρ⟩
    mem_snd_iff := fun ρ => L.mem_snd_iff ⟨ρ.1, h1 ρ⟩ }, rfl, rfl⟩

/-- **The orientation**: in genus zero the surface `Σ#` is a torus, and its two generators can run
along the factors of the torus, the first of them along the first factor. -/
theorem exists_torusFactors {U₀ U₁ : Set Y} (h : IsHeegaardSplitting 0 U₀ U₁) :
    ∃ L : FramedLagrangians h,
      FundamentalGroup.RepresentsLoop (L.sumGenerators (.of (.inl 0)))
        (FurtherNotions.TorusFactors.first L.ball (U₀ ∩ U₁)) ∧
      FundamentalGroup.RepresentsLoop (L.sumGenerators (.of (.inr 0)))
        (FurtherNotions.TorusFactors.second L.ball (U₀ ∩ U₁)) := by
  obtain ⟨p, hp⟩ := h.inter_nonempty
  obtain ⟨σ⟩ := nonempty_generators h ⟨p, hp⟩
  obtain ⟨b, hz, e₀, hb, hbU, -⟩ := exists_ball_sumGenerators h ⟨p, hp⟩ σ
  have hV : ∀ x, b x ∈ U₀ ∩ U₁ ↔ x.2 = 0 := fun x => by
    rw [mem_inter_iff, (hbU x).1, (hbU x).2, le_antisymm_iff]
  have := pathConnectedSpace_surface h hb hV
  obtain ⟨e, he, h1, h2⟩ := FurtherNotions.TorusFactors.exists_generators hb hV e₀
  obtain ⟨A, c, hc, hA₀, hA₁⟩ := exists_lagrangianPair h hb hbU (φ := σ) (e := e) isEmptyElim
  exact ⟨{ A with
    ball := b
    isOpenEmbedding_ball := hb
    ball_mem_iff := hbU
    basePoint := ⟨p, hp, hz⟩
    generators := σ
    sumGenerators := e
    sumGenerators_castSucc := isEmptyElim
    sumGenerators_relator := he
    classOf := c
    isTwistedCharacterVariety := hc
    mem_fst_iff := hA₀
    mem_snd_iff := hA₁ }, h1, h2⟩

end Existence

section ConnectedSum

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)

/-- The connected sum of the manifold and the thickened torus is a Hausdorff space. -/
theorem t2Space_torusSum : T2Space (TorusSum L.ball) := TorusSum.t2Space L.isOpenEmbedding_ball

/-- The manifold without `z` and the thickened torus without a point are open in the connected sum.
-/
theorem isOpenEmbedding_pieces : IsOpenEmbedding (TorusSum.inl L.ball) ∧
    IsOpenEmbedding (TorusSum.inr L.ball) ∧
      range (TorusSum.inl L.ball) ∪ range (TorusSum.inr L.ball) = univ := by
  obtain ⟨h1, h2, -⟩ := TorusSum.facts L.isOpenEmbedding_ball
  refine ⟨h1, h2, eq_univ_of_forall ?_⟩
  rintro ⟨y | q⟩
  exacts [.inl ⟨y, rfl⟩, .inr ⟨q, rfl⟩]

/-- The twisted representations take every loop around `w` to `-1`. -/
theorem apply_meridian (ρ : TwistedRep L.sumGenerators) {γ} (hγ : FundamentalGroup.RepresentsLoop γ
    (TorusSum.meridian L.ball (U₀ ∩ U₁))) : ρ.1 γ = -1 := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 (L.sumGenerators_relator.isConj hγ)
  rw [map_mul, map_mul, ρ.2, map_inv]
  simp

/-- **The compression bodies**: a twisted representation extends over one of them if and only if its
restriction to the closed surface comes from the handlebody. -/
theorem mem_iff_exists (ρ : TwistedRep L.sumGenerators) :
    let x (s : Fin g ⊕ Fin g) := ρ.1 (L.sumGenerators (.of (s.map Fin.castSucc Fin.castSucc)))
    (L.classOf ρ ∈ L.fst.carrier ↔
      ∃ σ : FundamentalGroup U₀ ⟨L.basePoint, L.basePoint.2.1.1⟩ →* SL(2, ℂ),
        ∀ s, x s = σ (inclusionMap inter_subset_left _ (L.generators (.of s)))) ∧
    (L.classOf ρ ∈ L.snd.carrier ↔
      ∃ σ : FundamentalGroup U₁ ⟨L.basePoint, L.basePoint.2.1.2⟩ →* SL(2, ℂ),
        ∀ s, x s = σ (inclusionMap inter_subset_right _ (L.generators (.of s)))) :=
  ⟨L.classOf_mem_fst_iff ρ, L.classOf_mem_snd_iff ρ⟩

end ConnectedSum

section Lagrangians

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)

/-- The homomorphism from the group of the surface to that of the first handlebody. -/
abbrev toFst : SurfaceGroup g →* FundamentalGroup U₀ ⟨L.basePoint, L.basePoint.2.1.1⟩ :=
  (inclusionMap inter_subset_left _).comp L.generators.toMonoidHom

/-- The homomorphism from the group of the surface to that of the second handlebody. -/
abbrev toSnd : SurfaceGroup g →* FundamentalGroup U₁ ⟨L.basePoint, L.basePoint.2.1.2⟩ :=
  (inclusionMap inter_subset_right _).comp L.generators.toMonoidHom

/-- **The chart around the representations of the closed surface**: the tuples near them, completed
by a last pair, are an open part of the twisted character variety.  It contains both Lagrangians,
which consist of the tuples that come from representations of the groups of the handlebodies. -/
theorem exists_chart : ∃ κ : twistedNeighbourhood g → L.ambient, IsOpenEmbedding κ ∧
    (∀ x ρ, ρ.matrices = stabilise x.1 → κ x = L.classOf ρ) ∧
    κ '' (Subtype.val ⁻¹' factoringTuples (toFst L)) = L.fst.carrier ∧
    κ '' (Subtype.val ⁻¹' factoringTuples (toSnd L)) = L.snd.carrier := by
  obtain ⟨A, m, hm, hm', -⟩ := exists_explicitPair h _ L.generators
  choose r hr using fun x : twistedNeighbourhood g => exists_matrices_eq L.sumGenerators
    (stabilise_mem_twistedRepresentations x.2.1 x.2.2)
  let e : twistedNeighbourhood g ≃ₜ A.ambient :=
    (hm.isEmbedding.toHomeomorph.trans (.setCongr hm')).symm
  have he : ∀ x, m (e x) = x := fun x => congrArg Subtype.val (e.symm_apply_apply x)
  have h1 := isOpenEmbedding_classOf L.isTwistedCharacterVariety hm hm'
    (r := r ∘ e.symm) fun x => hr _
  refine ⟨L.classOf ∘ r, ?_, fun x ρ h =>
    congrArg L.classOf (matrices_injective ((hr x).trans h.symm)),
    L.image_fst Subtype.range_coe hr, L.image_snd Subtype.range_coe hr⟩
  exact (funext fun x => congrArg (L.classOf ∘ r) (e.symm_apply_apply x) :
    (L.classOf ∘ r ∘ e.symm) ∘ e = L.classOf ∘ r) ▸ h1.1.comp e.isOpenEmbedding

/-- In genus zero the manifold is one point: the representations of the torus without a point that
take the loop around it to `-1` are all conjugate. -/
theorem nonempty_unique {U₀ U₁ : Set Y} {h : IsHeegaardSplitting 0 U₀ U₁}
    (L : FramedLagrangians h) : Nonempty (Unique L.ambient) := by
  obtain ⟨κ, -⟩ := exists_chart L
  have h1 : (tupleArray 1 : SurfaceTuple 0) ∈ factoringTuples (toFst L) := by
    rw [factoringTuples_eq_range]
    exact ⟨1, rfl⟩
  have h2 : ∀ ρ : TwistedRep L.sumGenerators, ρ.1 (L.sumGenerators (.of (.inl 0))) *
      ρ.1 (L.sumGenerators (.of (.inr 0))) * (ρ.1 (L.sumGenerators (.of (.inl 0))))⁻¹ *
        (ρ.1 (L.sumGenerators (.of (.inr 0))))⁻¹ = -1 := fun ρ => by
    have h : Surface.surfaceRelator (0 + 1) = .of (.inl 0) * .of (.inr 0) * (.of (.inl 0))⁻¹ *
      (.of (.inr 0))⁻¹ := by simp [Surface.surfaceRelator]
    simpa only [map_mul, map_inv] using
      (congrArg (fun w => ρ.1 (L.sumGenerators w)) h).symm.trans ρ.2
  refine ⟨⟨⟨κ ⟨_, h1.1⟩⟩, fun x => ?_⟩⟩
  obtain ⟨ρ, rfl⟩ := L.isTwistedCharacterVariety.1 x
  obtain ⟨ρ', hρ'⟩ := L.isTwistedCharacterVariety.1 (κ ⟨_, h1.1⟩)
  obtain ⟨K, hK, hK'⟩ := exists_conj_of_commutator_eq_neg_one (h2 ρ) (h2 ρ')
  refine ((L.isTwistedCharacterVariety.2.1 _ _).2 ⟨K, fun γ => ?_⟩).trans hρ'
  have h3 : ρ'.1.comp L.sumGenerators.toMonoidHom =
      (MulAut.conj K).toMonoidHom.comp (ρ.1.comp L.sumGenerators.toMonoidHom) :=
    FreeGroup.ext_hom _ _ (Sum.rec (Fin.forall_fin_one.2 hK.symm) (Fin.forall_fin_one.2 hK'.symm))
  simpa using DFunLike.congr_fun h3 (L.sumGenerators.symm γ)

/-- The Lagrangians are homeomorphic to the sets of tuples which come from the handlebodies. -/
theorem nonempty_homeomorph_factoringTuples :
    Nonempty (factoringTuples (toFst L) ≃ₜ L.fst.carrier) ∧
    Nonempty (factoringTuples (toSnd L) ≃ₜ L.snd.carrier) := by
  obtain ⟨κ, hκ, -, hf, hs⟩ := exists_chart L
  have key : ∀ {T : Set (SurfaceTuple g)} {C : Set L.ambient}, T ⊆ twistedNeighbourhood g →
      κ '' (Subtype.val ⁻¹' T) = C → Nonempty (T ≃ₜ C) := fun {T C} hT hC =>
    ⟨(Homeomorph.setCongr
      (Subtype.image_preimage_val _ T |>.trans (inter_eq_right.2 hT))).symm.trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
        ((hκ.isEmbedding.homeomorphImage _).trans (.setCongr hC)))⟩
  exact ⟨key (fun x hx => hx.1) hf, key (fun x hx => hx.1) hs⟩

/-- Both Lagrangians are copies of `SL₂(ℂ)^g`. -/
theorem nonempty_homeomorph : Nonempty ((Fin g → SL(2, ℂ)) ≃ₜ L.fst.carrier) ∧
    Nonempty ((Fin g → SL(2, ℂ)) ≃ₜ L.snd.carrier) := by
  obtain ⟨w₀, w₁, h₀, h₁⟩ := SkeinFloer.exists_words h _ L.generators
  obtain ⟨e₀⟩ := SkeinFloer.nonempty_homeomorph_factoringTuples (toFst L) h₀
  obtain ⟨e₁⟩ := SkeinFloer.nonempty_homeomorph_factoringTuples (toSnd L) h₁
  obtain ⟨⟨f₀⟩, ⟨f₁⟩⟩ := nonempty_homeomorph_factoringTuples L
  exact ⟨⟨e₀.trans f₀⟩, ⟨e₁.trans f₁⟩⟩

/-- The square roots `S` and `T` of the canonical bundle are isomorphic. -/
def AreIsomorphic {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Coord n) X]
    [IsManifold 𝓘(ℂ, Coord n) ω X] (S T : CanonicalRoot n X) : Prop :=
  ∃ φ : ∀ x, S.fibre x →L[ℂ] T.fibre x,
    (Continuous fun x => Bundle.TotalSpace.mk' (ℂ →L[ℂ] ℂ)
      (E := fun x => S.fibre x →L[ℂ] T.fibre x) x (φ x)) ∧
    ∀ x s, T.square x (φ x s) = S.square x s

/-- The Lagrangians have only one spin structure. -/
theorem exists_spin_iso (S : CanonicalRoot (g * 3) L.fst.carrier)
    (T : CanonicalRoot (g * 3) L.snd.carrier) :
    AreIsomorphic L.fst.spin S ∧ AreIsomorphic L.snd.spin T := by
  obtain ⟨w₀, w₁, h₀, h₁⟩ := SkeinFloer.exists_words h _ L.generators
  have := (SkeinFloer.simplyConnectedSpace_factoringTuples (toFst L) h₀).1
  have := (SkeinFloer.simplyConnectedSpace_factoringTuples (toSnd L) h₁).1
  obtain ⟨⟨f₀⟩, ⟨f₁⟩⟩ := nonempty_homeomorph_factoringTuples L
  have : SimplyConnectedSpace L.fst.carrier := f₀.symm.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace L.snd.carrier := f₁.symm.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨L.fst.spin.exists_hom_square_eq S, L.snd.spin.exists_hom_square_eq T⟩

/-- **The Lagrangians meet in the representation variety of the group of `Y`**: a representation
stands for the twisted one with its values at the first generators and a fixed anticommuting last
pair. -/
theorem exists_homeomorph_inter :
    let _ := CharacterVariety.repTopology (FundamentalGroup Y L.basePoint.1)
    ∃ e : (FundamentalGroup Y L.basePoint.1 →* SL(2, ℂ)) ≃ₜ ↥(L.fst.carrier ∩ L.snd.carrier),
      ∀ (η : FundamentalGroup Y L.basePoint.1 →* SL(2, ℂ)) (ρ : TwistedRep L.sumGenerators),
        (∀ s : Fin g ⊕ Fin g, ρ.matrices (s.map Fin.castSucc Fin.castSucc) =
          (η (Splitting.surfaceToSpace U₀ U₁ ⟨L.basePoint, L.basePoint.2.1⟩
            (L.generators (.of s)))).1) →
        ρ.matrices (.inl (Fin.last g)) = !![Complex.I, 0; 0, -Complex.I] →
        ρ.matrices (.inr (Fin.last g)) = !![0, 1; -1, 0] → e η = L.classOf ρ := by
  intro _
  obtain ⟨w₀, w₁, h₀, h₁⟩ := SkeinFloer.exists_words h _ L.generators
  obtain ⟨-, e, he⟩ := exists_homeomorph_intersection ⟨_, L.generators, w₀, w₁, h₀, h₁⟩ h
  refine ⟨e.trans (L.isIntersection.isEmbedding.toHomeomorph.trans
    (.setCongr L.isIntersection.range_eq)), fun η ρ hs ha hb => ?_⟩
  refine FramedLagrangians.ofMatrices_eq (x := e η) (funext fun s => Eq.symm ?_)
  have hC : commutatorProduct (e η).1 = 1 := commutatorProduct_of_mem (e η).2.1
  have h1 : ∀ s : Fin g ⊕ Fin g, stabilise (e η).1 (s.map Fin.castSucc Fin.castSucc) =
      ρ.matrices (s.map Fin.castSucc Fin.castSucc) := fun s =>
    (stabilise_castSucc _ s).trans ((he η s).trans (hs s).symm)
  obtain ⟨h2, h3⟩ := slice_one
  rcases s with i | i <;> refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [stabilise, hC, h2, Sum.elim_inl, Fin.snoc_last]
    exact ha.symm
  · exact h1 (.inl i)
  · simp only [stabilise, hC, h3, Sum.elim_inr, Fin.snoc_last]
    exact hb.symm
  · exact h1 (.inr i)

/-- In a simply connected manifold the Lagrangians meet in one point, and so are different unless
the genus is zero. -/
theorem exists_inter_eq_singleton [SimplyConnectedSpace Y] :
    (∃ x, L.fst.carrier ∩ L.snd.carrier = {x}) ∧ (0 < g → L.fst.carrier ≠ L.snd.carrier) := by
  let _ := CharacterVariety.repTopology (FundamentalGroup Y L.basePoint.1)
  obtain ⟨e, -⟩ := exists_homeomorph_inter L
  have hs : Subsingleton ↥(L.fst.carrier ∩ L.snd.carrier) := e.symm.injective.subsingleton
  refine ⟨exists_eq_singleton_iff_nonempty_subsingleton.2
    ⟨⟨_, (e 1).2⟩, subsingleton_coe _ |>.1 hs⟩, fun hg heq => ?_⟩
  obtain ⟨⟨f⟩, -⟩ := nonempty_homeomorph L
  rw [← heq, inter_self] at hs
  have h1 : (-1 : SL(2, ℂ)) = 1 :=
    congrFun (f.injective (Subsingleton.elim (f fun _ => -1) (f 1))) ⟨0, hg⟩
  have h2 := congrFun (congrFun (congrArg Subtype.val h1) 0) 0
  norm_num at h2

end Lagrangians

section Clifford

variable {g : ℕ}

/-- Let half of the standard generators die in a free group of rank `g` onto which the group of the
surface maps.  Then the representations of this group have all values with `1` at these generators.
-/
theorem exists_rep_iff_of_dies {π : Type u} [Group π] (ι : SurfaceGroup g →* π)
    (hι : Function.Surjective ι) (hπ : Nonempty (FreeGroupBasis (Fin g) π))
    {a b : Fin g → Fin g ⊕ Fin g} (hab : ∀ s, s ∈ range a ∪ range b)
    (ha : ∀ i, ι (.of (a i)) = 1) (x : Fin g ⊕ Fin g → SL(2, ℂ)) :
    (∃ σ : π →* SL(2, ℂ), ∀ s, x s = σ (ι (.of s))) ↔ ∀ i, x (a i) = 1 := by
  obtain ⟨B⟩ := hπ
  let f := FreeGroup.lift fun i => ι (PresentedGroup.of (b i))
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← MonoidHom.range_eq_top.2 hι,
      MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hab s
    · exact (ha i).symm ▸ one_mem _
    · exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
  have hi : Function.Injective f := .of_comp (f := B.repr)
    (FreeGroup.injective_of_surjective_endomorphism (f := B.repr.toMonoidHom.comp f)
      (B.repr.surjective.comp hf))
  let e := MulEquiv.ofBijective f ⟨hi, hf⟩
  refine ⟨fun ⟨σ, hσ⟩ i => by rw [hσ, ha, map_one], fun h1 =>
    ⟨(FreeGroup.lift fun i => x (b i)).comp e.symm.toMonoidHom, fun s => ?_⟩⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hab s
  · rw [ha, map_one, h1]
  · rw [MonoidHom.comp_apply, show e.symm.toMonoidHom (ι (PresentedGroup.of (b i))) =
      FreeGroup.of i from e.symm_apply_eq.2 FreeGroup.lift_apply_of.symm, FreeGroup.lift_apply_of]

section

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}
  {h : IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h) (ρ : TwistedRep L.sumGenerators)

/-- If the generators `aᵢ` die in the first handlebody, the first Lagrangian is `Aᵢ = 1`. -/
theorem mem_fst_of_dies (ha : ∀ i, toFst L (.of (.inl i)) = 1) : L.classOf ρ ∈ L.fst.carrier ↔
    ∀ i : Fin g, ρ.1 (L.sumGenerators (.of (.inl i.castSucc))) = 1 := by
  obtain ⟨e, -⟩ := h.exists_homeomorph_fst
  exact (L.classOf_mem_fst_iff ρ).trans (exists_rep_iff_of_dies (toFst L)
    ((Splitting.surjective_map_surface_fst h _).comp L.generators.surjective)
    (nonempty_freeGroupBasis_of_homeomorph_handlebody e _) (b := .inr)
      (fun s => by cases s <;> simp) ha _)

/-- If the generators `bᵢ` die in the second handlebody, the second Lagrangian is `Bᵢ = 1`. -/
theorem mem_snd_of_dies (hb : ∀ i, toSnd L (.of (.inr i)) = 1) : L.classOf ρ ∈ L.snd.carrier ↔
    ∀ i : Fin g, ρ.1 (L.sumGenerators (.of (.inr i.castSucc))) = 1 := by
  obtain ⟨e, -⟩ := h.exists_homeomorph_snd
  exact (L.classOf_mem_snd_iff ρ).trans (exists_rep_iff_of_dies (toSnd L)
    ((Splitting.surjective_map_surface_snd h _).comp L.generators.surjective)
    (nonempty_freeGroupBasis_of_homeomorph_handlebody e _) (b := .inl)
      (fun s => by cases s <;> simp) hb _)

end

/-- **The splitting of the three-sphere into two solid tori**: there are generators `a`, dying in
the first solid torus, and `b`, dying in the second.  Then the Lagrangians are given by the value
`1` at `a` and at `b`. -/
theorem exists_clifford : ∃ L : FramedLagrangians isHeegaardSplitting_clifford,
    (toFst L (.of (.inl 0)) = 1 ∧ toSnd L (.of (.inr 0)) = 1) ∧
    (∀ ρ, L.classOf ρ ∈ L.fst.carrier ↔ ρ.1 (L.sumGenerators (.of (.inl 0))) = 1) ∧
    ∀ ρ, L.classOf ρ ∈ L.snd.carrier ↔ ρ.1 (L.sumGenerators (.of (.inr 0))) = 1 := by
  obtain ⟨μ, ha, hb, -⟩ := exists_meridians_clifford
  obtain ⟨L, hL⟩ := exists_framing_eq isHeegaardSplitting_clifford ⟨μ.base, μ.surfaceGroup⟩
  have key : ∀ f, framing L = f →
      (∀ i, inclusionMap inter_subset_left f.1 (f.2 (.of (.inl i))) = 1) →
      (∀ i, inclusionMap inter_subset_right f.1 (f.2 (.of (.inr i))) = 1) →
      (∀ i, toFst L (.of (.inl i)) = 1) ∧ ∀ i, toSnd L (.of (.inr i)) = 1 := by
    rintro _ rfl ha hb
    exact ⟨ha, hb⟩
  obtain ⟨ha, hb⟩ := key _ hL ha hb
  exact ⟨L, ⟨ha 0, hb 0⟩, fun ρ => (mem_fst_of_dies L ρ ha).trans Fin.forall_fin_one,
    fun ρ => (mem_snd_of_dies L ρ hb).trans Fin.forall_fin_one⟩

end Clifford

section Form

/-- **The symplectic form**: in genus one the representations which take the generators to
`diag (eˢ, e⁻ˢ)` and `diag (eᵗ, e⁻ᵗ)`, with a fixed last pair, are a holomorphic family in which the
form is `2 ds ∧ dt` at the trivial representation. -/
theorem form_eq_two {Y : Type u} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}
    {h : IsHeegaardSplitting 1 U₀ U₁} (L : FramedLagrangians h)
    {r : Coord 2 → TwistedRep L.sumGenerators}
    (hr : IsExpFamily r) :
    L.form (L.classOf (r 0)) ![mfderiv 𝓘(ℂ, Coord 2) 𝓘(ℂ, Coord (1 * 3) × Coord (1 * 3))
        (fun t => L.classOf (r t)) 0 (Pi.single 0 1 : Coord 2),
      mfderiv 𝓘(ℂ, Coord 2) 𝓘(ℂ, Coord (1 * 3) × Coord (1 * 3))
        (fun t => L.classOf (r t)) 0 (Pi.single 1 1 : Coord 2)] = 2 :=
  have h1 := IsExpFamily.twistedSurfaceForm_eq_two hr
  ((L.isTwistedCharacterVariety.2.2 2 r 0 h1.1).2 _ _).trans h1.2

/-- Such a family for the splitting of the three-sphere into two solid tori. -/
theorem exists_form_eq_two : ∃ (L : FramedLagrangians isHeegaardSplitting_clifford)
    (r : Coord 2 → TwistedRep L.sumGenerators),
    IsExpFamily r ∧
    L.form (L.classOf (r 0)) ![mfderiv 𝓘(ℂ, Coord 2) 𝓘(ℂ, Coord (1 * 3) × Coord (1 * 3))
        (fun t => L.classOf (r t)) 0 (Pi.single 0 1 : Coord 2),
      mfderiv 𝓘(ℂ, Coord 2) 𝓘(ℂ, Coord (1 * 3) × Coord (1 * 3))
        (fun t => L.classOf (r t)) 0 (Pi.single 1 1 : Coord 2)] = 2 := by
  obtain ⟨L, -⟩ := exists_clifford
  obtain ⟨r, hr⟩ := exists_isExpFamily L.sumGenerators
  exact ⟨L, r, hr, form_eq_two L hr⟩

end Form

end FurtherTheory.LagrangianFloer.FramedLagrangiansSanity

end
