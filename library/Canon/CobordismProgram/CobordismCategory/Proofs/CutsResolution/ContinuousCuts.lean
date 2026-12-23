import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.MarkedSimplices
import Canon.CobordismProgram.Submanifolds.Proofs.FamilySpace
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal

/-!
# Resolving families by continuously varying cuts

Let `R b μ` say that the level `b` is regular for the member `μ` of a class of families.  A chain
of cuts on a family is an ordered tuple of continuous regular levels, any two of which agree on an
open set of parameters, so on each component they are everywhere equal or everywhere different.

Chains of cuts `a` with chains of constant regular levels `b` above them compare the two: over
fixed `a` the levels `b` exist near each parameter, and over fixed `b` all cuts move up to `b₀`.
So the families with chains of cuts model all families.

## Main definitions

* `CobordismProgram.CutsResolution.cutsClass F R p`: families with `p + 1` cuts.
* `CobordismProgram.CutsResolution.cutsSpaces F R`: their simplicial space.
* `CobordismProgram.CutsResolution.forgetCuts F R`: forgetting the cuts on the diagonal.

## Main results

* `CobordismProgram.CutsResolution.isWeakEquivalence_forgetCuts`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter
open CartesianMonoidalCategory (fst snd lift)
open Canon (TopologicalSimplex)
open scoped Topology

noncomputable section

namespace CobordismProgram.CutsResolution

open Submanifolds Bisimplicial

variable {M : Type} (F : FamilyClass M) (R : ℝ → M → Prop)

/-- The families with `p + 1` ordered continuous regular cuts, any two of which agree on an open
set. -/
def cutsClass (p : ℕ) : FamilyClass ((Fin (p + 1) → ℝ) × M) where
  IsMember v := (Continuous fun s ↦ (v s).1) ∧ (∀ i j, IsOpen {s | (v s).1 i = (v s).1 j}) ∧
    (∀ s, Monotone (v s).1 ∧ ∀ i, R ((v s).1 i) (v s).2) ∧ F.IsMember fun s ↦ (v s).2
  comp {P Q _ _ v} h φ := ⟨h.1.comp φ.continuous, fun i j ↦ (h.2.1 i j).preimage φ.continuous,
    fun s ↦ h.2.2.1 (φ s), F.comp h.2.2.2 φ⟩
  glue {P ι _ _ v} C hC hcov h := by
    refine ⟨?_, fun i j ↦ ?_, fun s ↦ ?_, F.glue C hC hcov fun k ↦ (h k).2.2.2⟩
    · exact (locallyFinite_of_finite C).continuous
        (iUnion_eq_univ_iff.2 hcov) hC fun k ↦ continuousOn_iff_continuous_domRestrict.2 (h k).1
    · rw [← isClosed_compl_iff]
      have e : {s | (v s).1 i = (v s).1 j}ᶜ =
          ⋃ k, Subtype.val '' ((Subtype.val : C k → P) ⁻¹' {s | (v s).1 i = (v s).1 j}ᶜ) := by
        ext s
        simp only [mem_iUnion, Subtype.image_preimage_coe, mem_inter_iff]
        exact ⟨fun hs ↦ (hcov s).imp fun k hk ↦ ⟨hk, hs⟩, fun ⟨_, _, hs⟩ ↦ hs⟩
      rw [e]
      exact isClosed_iUnion_of_finite fun k ↦
        (hC k).isClosedEmbedding_subtypeVal.isClosedMap _ ((h k).2.1 i j).isClosed_compl
    · obtain ⟨k, hk⟩ := hcov s
      exact (h k).2.2.1 ⟨s, hk⟩

/-- The simplicial space of families with chains of cuts. -/
def cutsSpaces : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj p := (cutsClass F R p.unop.len).space
  map θ := (cutsClass F R _).pushHom (cutsClass F R _) (fun x ↦ (x.1 ∘ θ.unop.toOrderHom, x.2))
    fun _ h ↦ ⟨continuous_pi fun i ↦
      (continuous_apply (θ.unop.toOrderHom i)).comp h.1, fun _ _ ↦ h.2.1 _ _,
      fun s ↦ ⟨(h.2.2.1 s).1.comp θ.unop.toOrderHom.monotone, fun _ ↦ (h.2.2.1 s).2 _⟩, h.2.2.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the cuts, on the diagonal. -/
def forgetCuts : diag.obj (cutsSpaces F R) ⟶ F.space where
  app _ := ↾fun v ↦ ⟨fun s ↦ (v.1 s).2, v.2.2.2.2⟩
  naturality _ _ _ := rfl

/-- The families for which a constant level is regular. -/
def regularAt (b : ℝ) : F.space.Subcomplex where
  obj _ := {v | ∀ s, R b (v.1 s)}
  map _ _ hv _ := hv _

/-- The families with cuts below a constant regular level. -/
def below (p : SimplexCategoryᵒᵖ) (b : ℝ) : ((cutsSpaces F R).obj p).Subcomplex where
  obj _ := {v | (∀ s, R b (v.1 s).2 ∧ (v.1 s).1 (Fin.last _) ≤ b) ∧
    IsOpen {s | (v.1 s).1 (Fin.last _) = b}}
  map φ _ hv := ⟨fun _ ↦ hv.1 _, hv.2.preimage (TopologicalSimplex.map φ.unop).continuous⟩

variable {F R}

/-- Deleting and repeating cuts keeps them below a level. -/
theorem map_mem_below {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') {b : ℝ} {l : SimplexCategoryᵒᵖ}
    {v : ((cutsSpaces F R).obj p).obj l} (h : v ∈ (below F R p b).obj l) :
    ((cutsSpaces F R).map θ).app l v ∈ (below F R p' b).obj l := by
  refine ⟨fun s ↦ ⟨(h.1 s).1, ((v.2.2.2.1 s).1 (Fin.le_last _)).trans (h.1 s).2⟩, ?_⟩
  have e : {s | (v.1 s).1 (θ.unop.toOrderHom (Fin.last _)) = b} =
      {s | (v.1 s).1 (θ.unop.toOrderHom (Fin.last _)) = (v.1 s).1 (Fin.last _)} ∩
        {s | (v.1 s).1 (Fin.last _) = b} := by
    ext s
    refine ⟨fun (hs : _ = b) ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩
    have h₁ := le_antisymm (h.1 s).2 (hs ▸ (v.2.2.2.1 s).1 (Fin.le_last _))
    exact ⟨hs.trans h₁.symm, h₁⟩
  show IsOpen {s | (v.1 s).1 (θ.unop.toOrderHom (Fin.last _)) = b}
  rw [e]
  exact (v.2.2.1 _ _).inter h.2

variable (F R)

/-- The families with a chain of cuts and, above it, chains of constant levels. -/
def cutsBelowLevels : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj p := markedSimplices (below F R p)
  map θ := SSet.Subcomplex.lift
    ((SSet.mappingSimplex _).ι ≫ nerve ℝ ◁ (cutsSpaces F R).map θ) (by
      rintro l - ⟨z, rfl⟩ i
      exact map_mem_below θ (z.2 i))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The same families, in degree `q` those with `q + 1` constant levels. -/
def levelsAboveCuts : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj q :=
    ({ obj := fun L ↦ {z | ∀ i, z.1 ∈ (below F R L (z.2.obj i)).obj L}
       map := fun φ z hz i ↦ (below F R _ _).map φ (map_mem_below φ (hz i)) } :
      (diag.obj (cutsSpaces F R) ⊗
        (Functor.const SimplexCategoryᵒᵖ).obj ((nerve ℝ).obj q) : SSet.{0}).Subcomplex)
  map {q q'} f := SSet.Subcomplex.lift
    (Subfunctor.ι _ ≫ _ ◁ (Functor.const SimplexCategoryᵒᵖ).map ((nerve ℝ).map f)) (by
      rintro l - ⟨z, rfl⟩ i
      exact z.2 _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The families with chains of constant regular levels, by the lengths of the chains. -/
def levelChains : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj q :=
    ({ obj := fun L ↦ {z | ∀ i, z.1 ∈ (regularAt F R (z.2.obj i)).obj L}
       map := fun φ z hz i ↦ (regularAt F R _).map φ (hz i) } :
      (F.space ⊗ (Functor.const SimplexCategoryᵒᵖ).obj ((nerve ℝ).obj q) : SSet.{0}).Subcomplex)
  map {q q'} f := SSet.Subcomplex.lift
    (Subfunctor.ι _ ≫ _ ◁ (Functor.const SimplexCategoryᵒᵖ).map ((nerve ℝ).map f)) (by
      rintro l - ⟨z, rfl⟩ i
      exact z.2 _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the cuts below chains of constant levels. -/
def forgetBelow : levelsAboveCuts F R ⟶ levelChains F R where
  app q := SSet.Subcomplex.lift (Subfunctor.ι _ ≫ forgetCuts F R ▷ _) (by
    rintro l - ⟨z, rfl⟩ i s
    exact ((z.2 i).1 s).1)
  naturality _ _ _ := rfl

open Classical in
/-- Cuts below a chain of levels move up to its first level. -/
theorem isWeakEquivalence_forgetBelow (q : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence ((forgetBelow F R).app q) := by
  let sec : (levelChains F R).obj q ⟶ (levelsAboveCuts F R).obj q :=
    { app := fun L ↦ ↾fun z ↦ ⟨(⟨fun s ↦ (fun _ ↦ z.1.2.obj 0, z.1.1.1 s),
          continuous_const, fun _ _ ↦ isOpen_const (p := z.1.2.obj 0 = z.1.2.obj 0),
          fun s ↦ ⟨monotone_const, fun _ ↦ z.2 0 s⟩, z.1.1.2⟩, z.1.2),
        fun i ↦ ⟨fun s ↦ ⟨z.2 i s, (z.1.2.map (homOfLE (Fin.zero_le i))).le⟩,
          isOpen_const (p := z.1.2.obj 0 = z.1.2.obj i)⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  let H : (levelsAboveCuts F R).obj q ⊗ Δ[1] ⟶ (levelsAboveCuts F R).obj q :=
    { app := fun L ↦ ↾fun z ↦ ⟨(⟨fun s ↦ (fun i ↦ if SSet.stdSimplex.asOrderHom z.2 i = 0
            then (z.1.1.1.1 s).1 i else z.1.1.2.obj 0, (z.1.1.1.1 s).2), ?_⟩, z.1.1.2), ?_⟩
      naturality := fun _ _ _ ↦ rfl }
  rotate_left
  · obtain ⟨⟨⟨⟨v, hv⟩, b⟩, hz⟩, φ⟩ := z
    have hle : ∀ i s, (v s).1 i ≤ b.obj 0 := fun i s ↦
      ((hv.2.2.1 s).1 (Fin.le_last i)).trans ((hz 0).1 s).2
    have hopen : ∀ i, IsOpen {s | (v s).1 i = b.obj 0} := fun i ↦ by
      have e : {s | (v s).1 i = b.obj 0} =
          {s | (v s).1 i = (v s).1 (Fin.last _)} ∩ {s | (v s).1 (Fin.last _) = b.obj 0} := by
        ext s
        refine ⟨fun (hs : _ = b.obj 0) ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩
        have h₁ := le_antisymm ((hz 0).1 s).2 (hs ▸ (hv.2.2.1 s).1 (Fin.le_last i))
        exact ⟨hs.trans h₁.symm, h₁⟩
      rw [e]
      exact (hv.2.1 _ _).inter (hz 0).2
    refine ⟨continuous_pi fun i ↦ ?_, fun i j ↦ ?_, fun s ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩,
      hv.2.2.2⟩
    · dsimp only
      split_ifs
      · exact (continuous_apply i).comp hv.1
      · exact continuous_const
    · dsimp only
      split_ifs
      · exact hv.2.1 i j
      · exact hopen i
      · simpa only [eq_comm] using hopen j
      · exact isOpen_const
    · have := (SSet.stdSimplex.asOrderHom φ).monotone hij
      dsimp only
      split_ifs with hi hj
      · exact (hv.2.2.1 s).1 hij
      · exact hle i s
      · exact absurd (le_antisymm (‹_ = (0 : Fin 2)› ▸ this) (Fin.zero_le _)) ‹_›
      · exact le_rfl
    · dsimp only
      split_ifs
      · exact (hv.2.2.1 s).2 i
      · exact ((hz 0).1 s).1
  · obtain ⟨⟨⟨⟨v, hv⟩, b⟩, hz⟩, φ⟩ := z
    intro i
    refine ⟨fun s ↦ ⟨((hz i).1 s).1, ?_⟩, ?_⟩
    · show ite _ _ _ ≤ _
      split_ifs
      · exact ((hz i).1 s).2
      · exact (b.map (homOfLE (Fin.zero_le i))).le
    · show IsOpen {s | ite _ _ _ = _}
      split_ifs
      · exact (hz i).2
      · exact isOpen_const
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ sec
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds H ?_ ?_)).symm ?_
  · ext L z
    refine Subtype.ext (Prod.ext (Subtype.ext (funext fun s ↦ Prod.ext (funext fun i ↦ ?_) rfl))
      rfl)
    exact if_pos (t := (z.1.1.1 s).1 i) (e := z.1.2.obj 0) (show SSet.stdSimplex.asOrderHom
      (SSet.stdSimplex.const 1 0 L : (Δ[1] : SSet.{0}).obj L) i = 0 from rfl)
  · ext L z
    refine Subtype.ext (Prod.ext (Subtype.ext (funext fun s ↦ Prod.ext (funext fun i ↦ ?_) rfl))
      rfl)
    exact if_neg (t := (z.1.1.1 s).1 i) (show ¬ SSet.stdSimplex.asOrderHom
      (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L) i = 0 from
        (by decide : ¬ (1 : Fin 2) = 0))
  · rfl

/-- Exchanging the cuts with the chains of levels above them. -/
def exchange : diag.obj (cutsBelowLevels F R) ⟶ diag.obj (levelsAboveCuts F R) where
  app _ := ↾fun z ↦ ⟨(z.1.2, z.1.1), z.2⟩
  naturality _ _ _ := rfl

/-- The diagonal of the chains of levels is the simplices with chains of regular levels. -/
def levelChainsToMarked : diag.obj (levelChains F R) ⟶ markedSimplices (regularAt F R) where
  app _ := ↾fun z ↦ ⟨(z.1.2, z.1.1), z.2⟩
  naturality _ _ _ := rfl

/-- The affine pullback of the families with cuts. -/
def cutsPullback (p : ℕ) : Canon.AffinePullback (cutsClass F R p).space :=
  .ofContinuous (fun u σ ↦ (cutsClass F R p).pull u σ) (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl

/-- **Families with chains of cuts model all families**, when near each parameter of a family
some level above any bound is regular. -/
theorem isWeakEquivalence_forgetCuts
    (hex : ∀ {n : ℕ} (v : F.space _⦋n⦌) (z : TopologicalSimplex n) (lo : ℝ),
      ∃ b, lo < b ∧ ∀ᶠ s in 𝓝 z, R b (v.1 s)) :
    Canon.IsWeakEquivalence (forgetCuts F R) := by
  have hmarked : Canon.IsWeakEquivalence (forgetMarks (regularAt F R)) := by
    refine isWeakEquivalence_forgetMarks _
      (.ofContinuous (fun u σ ↦ F.pull u σ) (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl)
      (fun b _ _ x σ h s ↦ h _) (fun σ a b ha hb ↦ ?_) fun σ z ↦ ?_
    · rcases le_total a b with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
    · obtain ⟨b, -, hb⟩ := hex σ z 0
      obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hb
      exact ⟨b, O, hOo, hzO, fun x hx s ↦ hO _ (hx ⟨s, rfl⟩)⟩
  have hcuts : ∀ p, Canon.IsWeakEquivalence (forgetMarks (below F R p)) := fun p ↦ by
    refine isWeakEquivalence_forgetMarks _ (cutsPullback F R _)
      (fun b _ _ x σ h ↦ ⟨fun s ↦ h.1 _,
        h.2.preimage (TopologicalSimplex.continuous_affinePoint x)⟩)
      (fun σ a b ha hb ↦ ?_) fun σ z ↦ ?_
    · rcases le_total a b with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
    · obtain ⟨b, hlt, hb⟩ := hex ⟨fun s ↦ (σ.1 s).2, σ.2.2.2.2⟩ z ((σ.1 z).1 (Fin.last _))
      have hlt' : ∀ᶠ s in 𝓝 z, (σ.1 s).1 (Fin.last _) < b :=
        ((continuous_apply _).comp σ.2.1).continuousAt.eventually_lt continuousAt_const hlt
      obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 (hb.and hlt')
      refine ⟨b, O, hOo, hzO, fun x hx ↦ ⟨fun s ↦
        ⟨(hO _ (hx ⟨s, rfl⟩)).1, (hO _ (hx ⟨s, rfl⟩)).2.le⟩, ?_⟩⟩
      convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem fun s hs ↦ (hO _ (hx ⟨s, rfl⟩)).2.ne hs
  let u : cutsBelowLevels F R ⟶ cutsSpaces F R :=
    { app := fun p ↦ forgetMarks (below F R p)
      naturality := fun _ _ _ ↦ rfl }
  have hu : Canon.IsWeakEquivalence (diag.map u) := (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_diag_map u fun p ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hcuts p))
  have hw : Canon.IsWeakEquivalence (diag.map (forgetBelow F R)) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_diag_map _ (isWeakEquivalence_forgetBelow F R))
  have : ∀ L, IsIso ((exchange F R).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.2) h) (congrArg (fun z ↦ z.1.1) h)),
      fun y ↦ ⟨⟨(y.1.2, y.1.1), y.2⟩, rfl⟩⟩
  have : IsIso (exchange F R) := NatIso.isIso_of_isIso_app _
  have : ∀ L, IsIso ((levelChainsToMarked F R).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.2) h) (congrArg (fun z ↦ z.1.1) h)),
      fun y ↦ ⟨⟨(y.1.2, y.1.1), y.2⟩, rfl⟩⟩
  have : IsIso (levelChainsToMarked F R) := NatIso.isIso_of_isIso_app _
  have e : exchange F R ≫ diag.map (forgetBelow F R) ≫ levelChainsToMarked F R ≫
      forgetMarks (regularAt F R) = diag.map u ≫ forgetCuts F R := rfl
  exact (Canon.IsWeakEquivalence.comp_iff_right hu).1
    (e ▸ (Canon.IsWeakEquivalence.of_isIso _).comp
      (hw.comp ((Canon.IsWeakEquivalence.of_isIso _).comp hmarked)))

end CobordismProgram.CutsResolution
