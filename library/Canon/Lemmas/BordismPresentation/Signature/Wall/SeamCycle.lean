/-
The seam of a fundamental cycle of a piece gluing.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Edge
import Canon.Lemmas.BordismPresentation.Signature.Wall.Outward
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.SpherePointCocycle

/-!
# The seam of a fundamental cycle

In a piece gluing of two bounding manifolds a small fundamental cycle is the sum of chains in the
two thickened halves.  The boundary of the first summand has a part in the overlap; it retracts
onto the piece, where it is a fundamental cycle for the orientation of the piece as a part of the
boundary of the first half.

## Main results

* `Manifold.IsLocalCycleAt.of_deformation`: a chain moved into a half represents its orientation.
* `Manifold.IsLocalCycleAt.of_linearCombination_eq_one`: a point cocycle with value one.
* `BordismB.IsPieceGluing.exists_isFundamentalCycle_seam`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {d : ℕ} {x : M}

omit [FiniteDimensional ℝ E'] [T2Space M'] in
/-- A chain represents the orientation when its image under an orientation preserving map,
injective at the point, takes the value one on a point cocycle with value one on a chain which
represents the orientation. -/
theorem IsLocalCycleAt.of_linearCombination_eq_one (hE : finrank ℝ E = d + 1)
    (hE' : finrank ℝ E' = d + 1) (f : C(M, M')) (hx : I.IsInteriorPoint x)
    (hx' : I'.IsInteriorPoint (f x)) (hf : MDifferentiableAt I I' f x) (ho : o.PreservesAt o' f x)
    (hfx : ∀ y, f y = f x → y = x) {a : singularChain M (d + 1)}
    (ha : singularChainBoundary M (d + 1) a ∈ singularChainsIn M {x}ᶜ d)
    {ψ : singularCochain M' ℝ (d + 1)} (hψ : singularCoboundary ℝ M' ℝ (d + 1) ψ = 0)
    (hψx : IsVanishingOn ψ {f x}ᶜ) {z : singularChain M' (d + 1)} (hz : IsLocalCycleAt o' z (f x))
    (hψz : Finsupp.linearCombination ℤ ψ z = 1)
    (hψa : Finsupp.linearCombination ℤ ψ (singularChainPush (d + 1) f a) = 1) :
    IsLocalCycleAt o a x := by
  obtain ⟨y₀, -, hy⟩ := exists_forall_isLocalCycleAt o hE (isCompact_singleton (x := x))
    (fun y hy => (show y = x from hy) ▸ hx)
  obtain ⟨k, w, u, hu, hw⟩ := (hy x rfl).exists_homologousRel_zsmul hE hx ha
  have h1 : HomologousRel {f x}ᶜ (k • singularChainPush (d + 1) f y₀)
      (singularChainPush (d + 1) f a) :=
    ⟨singularChainPush _ f w, singularChainPush _ f u,
      singularChainPush_mem_singularChainsIn _ f (S := {x}ᶜ) (T := {f x}ᶜ)
        (fun y hy hy' => hy (hfx y hy')) hu, by
      rw [singularChainBoundary_singularChainPush]
      rw [show singularChainBoundary M (d + 1 + 1) w = _ from hw, map_sub, map_sub, map_smul]
      rfl⟩
  have h2 := h1.linearCombination_eq hψx hψ
  rw [map_smul, hψa, (IsLocalCycleAt.homologousRel hE' hx'
    ((hy x rfl).push hE f hx hx' hf ho hfx) hz).linearCombination_eq hψx hψ, hψz,
    zsmul_eq_mul, mul_one] at h2
  obtain rfl : k = 1 := by exact_mod_cast h2
  exact (hy x rfl).of_homologousRel ⟨w, u, hu, by rw [hw, one_smul]⟩

/-- A chain moved by a deformation into the source of an orientation preserving map represents
the orientation there when it represented the orientation before. -/
theorem IsLocalCycleAt.of_deformation (hE : finrank ℝ E = d + 1) (hE' : finrank ℝ E' = d + 1)
    (f : C(M, M')) (hx : I.IsInteriorPoint x) (hx' : I'.IsInteriorPoint (f x))
    (hf : MDifferentiableAt I I' f x) (ho : o.PreservesAt o' f x)
    (hfx : ∀ y, f y = f x → y = x) {A : Set M'} (G : C(unitInterval × A, M'))
    (hG0 : ∀ y, G (0, y) = y) {r : C(A, M)} (hG1 : ∀ y, G (1, y) = f (r y)) {T : Set A}
    (hT : ∀ y ∈ T, ∀ t, G (t, y) ≠ f x) {a : singularChain A (d + 1)}
    (ha : singularChainBoundary A (d + 1) a ∈ singularChainsIn A T d)
    (hloc : IsLocalCycleAt o'
      (singularChainPush (d + 1) ((ContinuousMap.id M').restrict A) a) (f x)) :
    IsLocalCycleAt o (singularChainPush (d + 1) r a) x := by
  obtain ⟨u, hu, -, hum⟩ := exists_singularChainBoundary_prismOperator G (d + 1) a
  have hu' : u ∈ singularChainsIn M' {f x}ᶜ (d + 1) := hum T _ (fun y hy t => hT y hy t) ha
  rw [show homotopySlice G 0 = (ContinuousMap.id M').restrict A from ContinuousMap.ext hG0,
    show homotopySlice G 1 = f.comp r from ContinuousMap.ext hG1, singularChainPush_comp] at hu
  obtain ⟨ψ, hψ, hψx, hψ1⟩ :=
    hloc.exists_cocycle_isVanishingOn_compl_singleton hE' hx'
  refine of_linearCombination_eq_one hE hE' f hx hx' hf ho hfx ?_ hψ hψx hloc hψ1 ?_
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn d r (S := T) (T := {x}ᶜ) (fun y hy hy' => ?_) ha
    exact hT y hy 1 ((hG1 y).trans (congrArg f hy'))
  · exact ((HomologousRel.linearCombination_eq hψx hψ ⟨_, u, hu', hu⟩).symm.trans hψ1 :)

end Manifold

namespace BordismB.IsPieceGluing

open BordismPresentation.Signature BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {q : Manifold.Orientation I Q}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J 1 F]
  {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q} {e : F → P} {e' : F → P'}
  {j : W.carrier → Z.carrier} {j' : Y.carrier → Z.carrier}
  {A B : Set Z.carrier} {h : C(unitInterval × A, A)} {h' : C(unitInterval × B, B)}

/-- **The seam of a fundamental cycle.**  Let a fundamental cycle of a piece gluing be the sum of
chains in thickened halves, and let the boundary of the first one be the sum of a chain in the
boundary and a chain `c` in the overlap.  There is a fundamental cycle of the piece, oriented as a
part of the boundary of the first half, whose boundary takes in `Z` the values of `∂c` on the
cochains which are closed on the overlap with the boundary. -/
theorem exists_isFundamentalCycle_seam {m : ℕ} (hE : finrank ℝ E = m + 1)
    (hE' : finrank ℝ E' = m + 1)
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (oF : Manifold.Orientation J F)
    (hoF : ∀ y, J.IsInteriorPoint y → MDifferentiableAt J I e y ∧ oF.PreservesAt o e y)
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h')
    (hBsub : B ⊆ range j' ∪ j '' (W.collar '' {p | Manifold.halfLineCoord p.1 < 1 / 4}))
    (θ : C(F, Z.carrier)) (hθ : ∀ y, θ y = j (W.collar (Manifold.halfLineMk 0, e y)))
    {z a b : singularChain Z.carrier (m + 1 + 1)}
    (hz : Manifold.IsFundamentalCycle Z.orientation z) (hab : z = a + b)
    (ha : a ∈ singularChainsIn Z.carrier A (m + 1 + 1))
    (hb : b ∈ singularChainsIn Z.carrier B (m + 1 + 1))
    {s c : singularChain Z.carrier (m + 1)}
    (hs : s ∈ singularChainsIn Z.carrier (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A) (m + 1))
    (hc : c ∈ singularChainsIn Z.carrier (A ∩ B) (m + 1))
    (hsc : singularChainBoundary Z.carrier (m + 1 + 1) a = s + c)
    (hcT : singularChainBoundary Z.carrier (m + 1) c ∈
      singularChainsIn Z.carrier (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A ∩ B) m) :
    ∃ zF : singularChain F (m + 1), Manifold.IsFundamentalCycle oF zF ∧
      ∀ Φ : singularCochain Z.carrier ℝ m,
        IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ m Φ)
          (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A ∩ B) →
        Finsupp.linearCombination ℤ Φ (singularChainBoundary Z.carrier (m + 1) c) =
          Finsupp.linearCombination ℤ Φ
            (singularChainPush m θ (singularChainBoundary F (m + 1) zF)) := by
  obtain ⟨⟨hjc, -⟩, ⟨hji, -⟩, ⟨hcov, -⟩, hloc, -⟩ := id hj
  have := W.compactSpace_boundary
  have hcolS : IsEmbedding fun x : P => W.collar (Manifold.halfLineMk 0, x) :=
    W.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkRight _)
  have : T2Space P := hcolS.t2Space
  have : CompactSpace F := he.1.compactSpace
  set S := ((𝓡∂ 1).prod I).boundary Z.carrier with hSdef
  have hfr : e '' J.boundary F ⊆ frontier (range e) := (he.frontier_range W).ge
  have hjemb : IsEmbedding j := (hjc.isClosedEmbedding hji).isEmbedding
  have hθr : range θ = range j ∩ range j' := by
    rw [show ⇑θ = fun y => j (W.collar (Manifold.halfLineMk 0, e y)) from funext hθ]
    exact hj.range_inter_range.symm
  have hθe : IsEmbedding θ := by
    refine (θ.continuous.isClosedEmbedding fun y y' hy => ?_).isEmbedding
    rw [hθ, hθ] at hy
    exact he.1.injective (congrArg Prod.snd (W.injective_collar (hji hy)))
  -- the part of the first half near its boundary, in collar coordinates
  let L : Set (EuclideanHalfSpace 1 × P) := {p | Manifold.halfLineCoord p.1 < 1 / 4}
  let col : C(EuclideanHalfSpace 1 × P, W.carrier) :=
    ⟨W.collar, W.isOpenEmbedding_collar.continuous⟩
  let jc : C(L, Z.carrier) := ⟨fun p => j (W.collar p.1),
    hjc.comp (col.continuous.comp continuous_subtype_val)⟩
  have hjce : IsEmbedding jc :=
    hjemb.comp (W.isOpenEmbedding_collar.isEmbedding.comp IsEmbedding.subtypeVal)
  have hnearB : range j ∩ B ⊆ range jc := by
    rintro x ⟨hxj, hxB⟩
    rcases hBsub hxB with hx | ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · obtain ⟨y, rfl⟩ := hθr.ge ⟨hxj, hx⟩
      refine ⟨⟨(Manifold.halfLineMk 0, e y), ?_⟩, (hθ y).symm⟩
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) < 1 / 4
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      norm_num
    · exact ⟨⟨p, hp⟩, rfl⟩
  have hjcS : ∀ p, jc p ∈ S → p.1.2 ∈ closure (range e)ᶜ := fun p hp => by
    obtain ⟨⟨t, x⟩, ⟨-, hx⟩, hp'⟩ := (hj.mem_boundary_left_iff hfr _).1 hp
    rwa [← congrArg Prod.snd (W.injective_collar hp')]
  have hnearS : range j ∩ S ⊆ range jc := by
    rintro _ ⟨⟨x, rfl⟩, hxS⟩
    obtain ⟨⟨t, x'⟩, ⟨ht, -⟩, rfl⟩ := (hj.mem_boundary_left_iff hfr _).1 hxS
    refine ⟨⟨(t, x'), ?_⟩, rfl⟩
    show Manifold.halfLineCoord t < 1 / 4
    obtain rfl : t = Manifold.halfLineMk 0 := ht
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    norm_num
  let inv : C(range jc, L) :=
    ⟨hjce.toHomeomorph.symm, hjce.toHomeomorph.symm.continuous⟩
  have hinv : ∀ x, jc (inv x) = x := fun x =>
    congrArg Subtype.val (hjce.toHomeomorph.apply_symm_apply x)
  have hstay : ∀ (t : unitInterval) (x : A), (x : Z.carrier) ∈ B → (h (t, x) : Z.carrier) ∈ B := by
    intro t x hx
    rcases hcov.ge (mem_univ x.1) with hxj | hxj
    · rwa [hA.fixed t x hxj]
    · exact hB.subset (hA.keep t x hxj)
  -- the retractions
  let iC : C(↥(A ∩ B), A) := ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let iS : C(↥(S ∩ A), A) := ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let hA1 : C(A, Z.carrier) := ⟨fun x => h (1, x),
    continuous_subtype_val.comp (h.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hA1B : ∀ x : ↥(A ∩ B), hA1 (iC x) ∈ B := fun x => hstay 1 _ x.2.2
  let toB : C(↥(A ∩ B), B) :=
    ⟨fun x => ⟨hA1 (iC x), hA1B x⟩, (hA1.comp iC).continuous.subtype_mk _⟩
  let K₀ : C(unitInterval × ↥(A ∩ B), Z.carrier) := ⟨fun p => h' (p.1, toB p.2),
    continuous_subtype_val.comp
      (h'.continuous.comp (continuous_fst.prodMk (toB.continuous.comp continuous_snd)))⟩
  have hK₀ : ∀ p, K₀ p ∈ range jc := fun p =>
    hnearB ⟨hB.keep p.1 _ (hA.apply_one_mem _), (h' _).2⟩
  let K : C(unitInterval × ↥(A ∩ B), P) := ⟨fun p => (inv ⟨K₀ p, hK₀ p⟩).1.2,
    continuous_snd.comp (continuous_subtype_val.comp
      (inv.continuous.comp (K₀.continuous.subtype_mk _)))⟩
  let liftC : C(↥(A ∩ B), L) :=
    ⟨fun x => inv ⟨hA1 (iC x), hnearB ⟨hA.apply_one_mem _, hA1B x⟩⟩,
      inv.continuous.comp ((hA1.comp iC).continuous.subtype_mk _)⟩
  let liftS : C(↥(S ∩ A), L) :=
    ⟨fun x => inv ⟨hA1 (iS x), hnearS ⟨hA.apply_one_mem _, hA.keep' 1 _ x.2.1⟩⟩,
      inv.continuous.comp ((hA1.comp iS).continuous.subtype_mk _)⟩
  let ρ : C(↥(A ∩ B), F) :=
    ⟨fun x => hθe.toHomeomorph.symm ⟨K₀ (1, x),
      hθr.ge ⟨hB.keep 1 _ (hA.apply_one_mem _), hB.apply_one_mem _⟩⟩,
      hθe.toHomeomorph.symm.continuous.comp
        ((K₀.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
  have hρ : ∀ x, θ (ρ x) = K₀ (1, x) := fun x =>
    congrArg Subtype.val (hθe.toHomeomorph.apply_symm_apply _)
  have hρS : ∀ x : ↥(A ∩ B), (x : Z.carrier) ∈ S → ρ x ∈ J.boundary F := fun x hx => by
    refine he.2.1.le (Or.inl ?_)
    have hS' : θ (ρ x) ∈ S := hρ x ▸ hB.keep' 1 _ (hA.keep' 1 _ hx)
    rw [hθ] at hS'
    obtain ⟨⟨t, x'⟩, ⟨-, hx'⟩, hp⟩ := (hj.mem_boundary_left_iff hfr _).1 hS'
    have hx2 : x' = e (ρ x) := congrArg Prod.snd (W.injective_collar hp)
    show e (ρ x) ∈ closure (range e)ᶜ
    exact hx2 ▸ hx' 
  have hK0 : ∀ x, K (0, x) = (liftC x).1.2 := fun x => by
    exact congrArg (fun z => (inv z).1.2)
      (Subtype.ext (congrArg Subtype.val (hB.apply_zero (toB x)) :))
  have hK1 : ∀ x, K (1, x) = e (ρ x) := fun x => by
    have h1 : j (W.collar (inv ⟨K₀ (1, x), hK₀ _⟩).1) =
        j (W.collar (Manifold.halfLineMk 0, e (ρ x))) :=
      (hinv _).trans ((hρ x).symm.trans (hθ _))
    exact congrArg Prod.snd (W.injective_collar (hji h1))
  -- the chains
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨c', hc'⟩ := hc
  obtain ⟨s', hs'⟩ := hs
  let v : C(A, Z.carrier) := (ContinuousMap.id Z.carrier).restrict A
  let vC : C(↥(A ∩ B), Z.carrier) := (ContinuousMap.id Z.carrier).restrict (A ∩ B)
  let vS : C(↥(S ∩ A), Z.carrier) := (ContinuousMap.id Z.carrier).restrict (S ∩ A)
  change singularChainPush (m + 1 + 1) v a' = a at ha'
  change singularChainPush (m + 1) vC c' = c at hc'
  change singularChainPush (m + 1) vS s' = s at hs'
  have hda' : singularChainBoundary A (m + 1 + 1) a' =
      singularChainPush (m + 1) iS s' + singularChainPush (m + 1) iC c' := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, ha', hsc, map_add]
    erw [← singularChainPush_comp, ← singularChainPush_comp]
    exact congrArg₂ _ hs'.symm hc'.symm
  have hdc' : singularChainBoundary ↥(A ∩ B) (m + 1) c' ∈
      singularChainsIn ↥(A ∩ B) (Subtype.val ⁻¹' S) m := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := vC) Subtype.val_injective ?_
    rw [show singularChainPush m vC (singularChainBoundary _ (m + 1) c') =
      singularChainBoundary Z.carrier (m + 1) c from
      (singularChainBoundary_singularChainPush (m + 1) vC c').symm.trans (congrArg _ hc')]
    exact singularChainsIn_mono (S := S ∩ A ∩ B) (T := vC '' (Subtype.val ⁻¹' S))
      (fun x hx => ⟨⟨x, hx.1.2, hx.2⟩, hx.1.1, rfl⟩) m hcT
  set zF := singularChainPush (m + 1) ρ c'
  have hzF : singularChainBoundary F (m + 1) zF ∈ singularChainsIn F (J.boundary F) m := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn m ρ (fun x hx => hρS x hx) hdc'
  refine ⟨zF, Manifold.isFundamentalCycle_iff.2 ⟨hE', hzF, fun y hy => ?_⟩, fun Φ hΦ => ?_⟩
  · -- the local class at an interior point
    obtain ⟨hyd, hyo⟩ := hoF y hy
    have hyb : y ∉ J.boundary F := (J.isInteriorPoint_iff_not_isBoundaryPoint y).1 hy
    have hq : e y ∉ closure (range e)ᶜ := fun hx => hyb (he.2.1.le (Or.inl hx))
    have : T2Space F := he.1.isEmbedding.t2Space
    let ec : C(F, P) := ⟨e, he.1.continuous⟩
    obtain ⟨y₀, -, hy₀'⟩ := Manifold.exists_forall_isLocalCycleAt oF hE'
      (isCompact_singleton (x := y)) (fun x hx => (show x = y from hx) ▸ hy)
    have hey₀ : Manifold.IsLocalCycleAt o (singularChainPush (m + 1) ec y₀) (e y) :=
      (hy₀' y rfl).push hE' ec hy (W.isInteriorPoint_boundary _) hyd hyo
        (fun x hx => he.1.injective hx)
    obtain ⟨ψ, hψ, hψq, hψ1⟩ := hey₀.exists_cocycle_isVanishingOn_compl_singleton hE
      (W.isInteriorPoint_boundary _)
    -- the part of the fundamental cycle in the first half, moved into it
    set q₀ : EuclideanHalfSpace 1 × P := (Manifold.halfLineMk (1 / 4), e y) with hq₀
    have hcoord : Manifold.halfLineCoord q₀.1 = 1 / 4 :=
      Manifold.halfLineCoord_mk_of_nonneg (by norm_num)
    have hq₀i : ((𝓡∂ 1).prod I).IsInteriorPoint (col q₀) :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb' => by
        have h0 := (W.collar_mem_boundary_iff q₀.1 q₀.2).1 hb'
        rw [hcoord] at h0
        norm_num at h0
    have hnL : q₀ ∉ L := fun hp => by
      change Manifold.halfLineCoord q₀.1 < 1 / 4 at hp
      rw [hcoord] at hp
      exact lt_irrefl _ hp
    have hnj : ∀ p, jc p ≠ j (col q₀) := fun p hp => hnL (W.injective_collar (hji hp) ▸ p.2)
    have hnB : j (col q₀) ∉ B := fun hx => by
      obtain ⟨p, hp⟩ := hnearB ⟨mem_range_self _, hx⟩
      exact hnj p hp
    have hnS : j (col q₀) ∉ S := fun hx => by
      obtain ⟨p, hp⟩ := hnearS ⟨mem_range_self _, hx⟩
      exact hnj p hp
    obtain ⟨hjd, hjo⟩ : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j (col q₀) ∧
        W.orientation.PreservesAt Z.orientation j (col q₀) := hloc _ fun ⟨p, hp, hp'⟩ => by
      rw [← W.injective_collar hp'] at hcoord
      rw [show Manifold.halfLineCoord (Prod.map id e p).1 = 0 from hp] at hcoord
      norm_num at hcoord
    have hi' : ((𝓡∂ 1).prod I).IsInteriorPoint (j (col q₀)) :=
      (hjd.isInteriorPoint_iff (by simp)).1 hq₀i
    let jm : C(W.carrier, Z.carrier) := ⟨j, hjc⟩
    let r₁ : C(A, W.carrier) := ⟨fun x => hjemb.toHomeomorph.symm ⟨hA1 x, hA.apply_one_mem x⟩,
      hjemb.toHomeomorph.symm.continuous.comp (hA1.continuous.subtype_mk _)⟩
    have hr₁ : ∀ x, j (r₁ x) = hA1 x := fun x =>
      congrArg Subtype.val (hjemb.toHomeomorph.apply_symm_apply _)
    let aW := singularChainPush (m + 1 + 1) r₁ a'
    let d : singularChain (EuclideanHalfSpace 1 × P) (m + 1) :=
      singularChainPush (m + 1) ((ContinuousMap.id _).restrict L)
        (singularChainPush (m + 1) liftS s' + singularChainPush (m + 1) liftC c')
    have hd : d ∈ singularChainsIn _ L (m + 1) := ⟨_, rfl⟩
    have hS₁ : r₁.comp iS = col.comp (((ContinuousMap.id _).restrict L).comp liftS) :=
      ContinuousMap.ext fun x => hji ((hr₁ _).trans
        (hinv ⟨hA1 (iS x), hnearS ⟨hA.apply_one_mem _, hA.keep' 1 _ x.2.1⟩⟩).symm)
    have hC₁ : r₁.comp iC = col.comp (((ContinuousMap.id _).restrict L).comp liftC) :=
      ContinuousMap.ext fun x => hji ((hr₁ _).trans
        (hinv ⟨hA1 (iC x), hnearB ⟨hA.apply_one_mem _, hA1B x⟩⟩).symm)
    have hdaW : singularChainBoundary W.carrier (m + 1 + 1) aW =
        singularChainPush (m + 1) col d := by
      rw [show singularChainBoundary W.carrier (m + 1 + 1) aW =
          singularChainPush (m + 1) r₁ (singularChainBoundary A (m + 1 + 1) a') from
        singularChainBoundary_singularChainPush _ r₁ a', hda', map_add]
      simp only [d, map_add, ← singularChainPush_comp, hS₁, hC₁]
    have hnW : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = m + 1 + 1 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, hE]; omega
    have hza : HomologousRel {j (col q₀)}ᶜ z a :=
      ⟨0, -b, Submodule.neg_mem _ (singularChainsIn_mono
        (fun x hx hx' => hnB ((show x = j (col q₀) from hx') ▸ hx)) _ hb), by
        rw [map_zero, hab]; abel⟩
    -- it represents the orientation
    have hloc' : Manifold.IsLocalCycleAt W.orientation aW (col q₀) := by
      refine Manifold.IsLocalCycleAt.of_deformation hnW hnW jm hq₀i hi'
        (hjd.mdifferentiableAt (by simp)) hjo (fun x hx => hji hx)
        (A := A) ⟨fun p => h p, continuous_subtype_val.comp h.continuous⟩
        (fun x => congrArg Subtype.val (hA.apply_zero x)) (fun x => (hr₁ x).symm)
        (T := Subtype.val ⁻¹' (S ∪ B)) (fun x hx t ht => ?_) ?_ ?_
      · rcases hx with hx | hx
        · exact hnS ((show (h (t, x) : Z.carrier) = j (col q₀) from ht) ▸ hA.keep' t x hx)
        · exact hnB ((show (h (t, x) : Z.carrier) = j (col q₀) from ht) ▸ hstay t x hx)
      · rw [hda']
        exact Submodule.add_mem _
          (singularChainPush_mem_singularChainsIn_of_forall _ iS (fun x => Or.inl x.2.1) s')
          (singularChainPush_mem_singularChainsIn_of_forall _ iC (fun x => Or.inr x.2.2) c')
      · show Manifold.IsLocalCycleAt _ (singularChainPush (m + 1 + 1) v a') _
        rw [ha']
        exact Manifold.IsLocalCycleAt.of_homologousRel (hz.2.2 _ hi') hza
    have hval := W.linearCombination_boundary_eq_of_isLocalCycleAt hE hψ hψq hey₀
      (by norm_num : (0 : ℝ) < 1 / 4) hd hdaW hloc'
    rw [hψ1] at hval
    let pr : C(EuclideanHalfSpace 1 × P, P) := ⟨Prod.snd, continuous_snd⟩
    change Finsupp.linearCombination ℤ ψ (singularChainPush (m + 1) pr d) = 1 at hval
    simp only [d, map_add, ← singularChainPush_comp] at hval
    rw [hψq.linearCombination_eq_zero (singularChainPush_mem_singularChainsIn_of_forall _
      (pr.comp (((ContinuousMap.id _).restrict L).comp liftS)) (T := {e y}ᶜ)
      (fun x hx => hq ((show (liftS x).1.2 = e y from hx) ▸ hjcS _
        ((hinv ⟨hA1 (iS x), hnearS ⟨hA.apply_one_mem _, hA.keep' 1 _ x.2.1⟩⟩).symm ▸
          hA.keep' 1 (iS x) x.2.1))) s'), zero_add] at hval
    -- the seam
    have hK : Finsupp.linearCombination ℤ ψ
        (singularChainPush (m + 1) (homotopySlice K 1) c') =
        Finsupp.linearCombination ℤ ψ (singularChainPush (m + 1) (homotopySlice K 0) c') := by
      obtain ⟨r, hr, -, hrm⟩ := exists_singularChainBoundary_prismOperator K (m + 1) c'
      have hr' : r ∈ singularChainsIn P {e y}ᶜ (m + 1) := hrm _ _ (fun x hx t ht => by
        have h5 := hjcS (inv ⟨K₀ (t, x), hK₀ _⟩) (by
          rw [hinv]
          exact hB.keep' t _ (hA.keep' 1 _ hx))
        exact hq ((show (inv ⟨K₀ (t, x), hK₀ _⟩).1.2 = e y from ht) ▸ h5)) hdc'
      have h1 := congrArg (Finsupp.linearCombination ℤ ψ) hr
      rw [← linearCombination_singularCoboundary_eq (R := ℝ), hψ, Finsupp.linearCombination_zero,
        LinearMap.zero_apply, map_sub, map_sub, hψq.linearCombination_eq_zero hr', sub_zero] at h1
      exact sub_eq_zero.1 h1.symm
    rw [show (homotopySlice K 1) = ec.comp ρ from ContinuousMap.ext hK1,
      show (homotopySlice K 0) = pr.comp (((ContinuousMap.id _).restrict L).comp liftC) from
        ContinuousMap.ext hK0, hval, singularChainPush_comp] at hK
    exact Manifold.IsLocalCycleAt.of_linearCombination_eq_one hE' hE ec hy
      (W.isInteriorPoint_boundary _) hyd hyo (fun x hx => he.1.injective hx)
      (singularChainsIn_mono (fun x hx hxy => hyb ((show x = y from hxy) ▸ hx)) m hzF)
      hψ hψq hey₀ hψ1 hK
  · -- the boundary
    let T := S ∩ A ∩ B
    let iT : C(↥T, ↥(A ∩ B)) :=
      ⟨fun x => ⟨x.1, x.2.1.2, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    let G : C(unitInterval × ↥T, Z.carrier) := ⟨fun p => h (p.1, iC (iT p.2)),
      continuous_subtype_val.comp (h.continuous.comp
        (continuous_fst.prodMk ((iC.comp iT).continuous.comp continuous_snd)))⟩
    let G' : C(unitInterval × ↥T, Z.carrier) := ⟨fun p => K₀ (p.1, iT p.2),
      K₀.continuous.comp (continuous_fst.prodMk (iT.continuous.comp continuous_snd))⟩
    have hG : ∀ p, G p ∈ T := fun p =>
      ⟨⟨hA.keep' p.1 _ p.2.2.1.1, (h _).2⟩, hstay p.1 _ p.2.2.2⟩
    have hG' : ∀ p, G' p ∈ T := fun p =>
      ⟨⟨hB.keep' p.1 _ (hA.keep' 1 _ p.2.2.1.1),
        hA.subset (hB.keep p.1 _ (hA.apply_one_mem _))⟩, (h' _).2⟩
    obtain ⟨t', ht'⟩ := hcT
    change singularChainPush m ((ContinuousMap.id Z.carrier).restrict T) t' = _ at ht'
    have hdt' : singularChainBoundary ↥T m t' = 0 := by
      refine singularChainPush_injective _ (f := (ContinuousMap.id Z.carrier).restrict T)
        Subtype.val_injective ?_
      rw [← singularChainBoundary_singularChainPush, ht', map_zero]
      exact singularChainBoundary_pred_singularChainBoundary (m + 1) c
    have hdc'' : singularChainBoundary ↥(A ∩ B) (m + 1) c' = singularChainPush m iT t' := by
      refine singularChainPush_injective _ (f := vC) Subtype.val_injective ?_
      rw [← singularChainBoundary_singularChainPush, hc']
      erw [← singularChainPush_comp]
      exact ht'.symm
    have e0 : homotopySlice G 0 = (ContinuousMap.id Z.carrier).restrict T :=
      ContinuousMap.ext fun x => congrArg Subtype.val (hA.apply_zero _)
    have e1 : homotopySlice G' 0 = homotopySlice G 1 :=
      ContinuousMap.ext fun x => congrArg Subtype.val (hB.apply_zero _)
    have e2 : homotopySlice G' 1 = (θ.comp ρ).comp iT := ContinuousMap.ext fun x => (hρ _).symm
    rw [show singularChainBoundary F (m + 1) zF = singularChainPush m ρ
        (singularChainBoundary ↥(A ∩ B) (m + 1) c') from
      singularChainBoundary_singularChainPush (m + 1) ρ c', hdc'', ← singularChainPush_comp,
      ← singularChainPush_comp, ← ht', ← e2, ← e0,
      linearCombination_singularChainPush_eq_of_homotopy_real G' hG' hΦ hdt', e1,
      linearCombination_singularChainPush_eq_of_homotopy_real G hG hΦ hdt']

end BordismB.IsPieceGluing
