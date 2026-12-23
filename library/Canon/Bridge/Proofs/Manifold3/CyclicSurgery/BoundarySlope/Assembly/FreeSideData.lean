/-
A side without a band is a second side of the tower.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.BandFree
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Chain
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sides

/-!
# The second side from a piece without a band

In a side without a band the capped surface is injective in the capped piece and lies, with the
strands outside it, in a locally indicable subgroup.  If capping has sections with any values on
the circles, this is the data that the tower asks of a second side.

## Main results

* `CyclicSurgery.Split.nonempty_freeSideData`
-/

open Set Topology
open Manifold3.CyclicSurgery (Tower.HasSections Tower.SideData)

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- **The second side.** The capped first piece with a locally indicable subgroup containing the
surface and, outside it, the strands is a second side of the tower. -/
theorem nonempty_freeSideData
    (hC : (S.circleKernel (Set.inclusion inter_subset_left x₀) univ).comap (S.surfaceHomOne x₀) ≤
      S.circleKernel x₀ univ)
    {A₀ : Subgroup (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
      S.circleKernel (Set.inclusion inter_subset_left x₀) univ)}
    (hLI : TreeSpelling.IsLocallyIndicable ↥A₀)
    (hle : ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀) univ)).comp
      (S.surfaceHomOne x₀)).range ≤ A₀)
    (hstr : ∀ j, QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀) univ)
        (S.strandOne x₀ j) ∈ A₀ ∧
      QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀) univ)
        (S.strandOne x₀ j) ∉
        ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀) univ)).comp
          (S.surfaceHomOne x₀)).range)
    (hsec : Tower.HasSections
      (QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) univ))
      fun j : Fin S.num => S.pieceLoop x₀ j) :
    Nonempty (Tower.SideData (S.surfaceHomOne x₀) (S.strandOne x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ)))
      (QuotientGroup.mk' (S.circleKernel x₀ univ))) := by
  set K := S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) univ
  let s := ((QuotientGroup.mk' K).comp (S.surfaceHomOne x₀)).codRestrict A₀ fun d => hle ⟨d, rfl⟩
  have hker : S.circleKernel x₀ univ ≤ s.ker := fun d hd => MonoidHom.mem_ker.2 (Subtype.ext
    ((QuotientGroup.eq_one_iff _).2
      (S.map_circleKernel_le_of_subset inter_subset_left x₀ univ ⟨d, hd, rfl⟩)))
  refine ⟨{ A := _
            A₀ := A₀
            isLocallyIndicable := hLI
            emb := QuotientGroup.lift _ s hker
            injective_emb := (injective_iff_map_eq_one _).2 fun z hz => ?_
            pm := QuotientGroup.mk' K
            pm_f := fun _ => rfl
            α := fun j => ⟨_, (hstr j).1⟩
            pm_str := fun _ _ => rfl
            notMem := fun j _ => ?_
            sections := hsec
            ker_le := ?_
            range_le := fun a _ => QuotientGroup.mk'_surjective _ a }⟩
  · induction z using QuotientGroup.induction_on with | _ d => ?_
    exact (QuotientGroup.eq_one_iff d).2
      (hC ((QuotientGroup.eq_one_iff (S.surfaceHomOne x₀ d)).1 (congrArg Subtype.val hz)))
  · rintro ⟨z, hz⟩
    induction z using QuotientGroup.induction_on with | _ d => ?_
    exact (hstr j).2 ⟨d, congrArg Subtype.val hz⟩
  · rw [QuotientGroup.ker_mk']
    refine (S.circleKernel_le_of_modEq _ fun k _ => exists_filledCircles_modEq S.num_pos k).trans ?_
    rw [S.circleKernel_filledCircles]
    exact Subgroup.normalClosure_mono fun _ ⟨i, hi, e⟩ => ⟨⟨i, Finset.mem_range.1 hi⟩, e⟩

end CyclicSurgery.Split

end
