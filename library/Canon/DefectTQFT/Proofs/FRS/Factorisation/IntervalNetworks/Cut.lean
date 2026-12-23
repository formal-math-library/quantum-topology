/-
Networks of a cut sheet along a collar bent in its half-discs.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.Redrawing
import Canon.Lemmas.DefectTQFT.FRS.Existence.PieceChange
import Canon.Lemmas.DefectTQFT.FRS.Existence.Sites
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapCollarExists
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Implant
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PolePiece

/-!
# Layouts of a cut sheet

A sheet cut along an interval has a layout along a collar bent in its half-discs which has in each
half-disc only the boundary and the piece at the pole.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_cutLayout`: the layout.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter
open RibbonGraphB (unitSquare)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (lineAngles)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

/-- **Layouts of a cut sheet.**  In the parts `-c ≤ side b * z` of the half-discs the set of the
layout has only the boundary, and at each pole stands the piece of the field on the bent collar. -/
theorem exists_cutLayout (Y : IntervalCut X f ε M N U U' ψ ψ') (hf : IsIntervalCollar X f ε M N)
    {r : ℝ → ℝ} (hr : IsLineRadius r) (D : Double Y.sheet) :
    ∃ c δ κ : ℝ, 0 < c ∧ c < ε ∧ δ ∈ Ioo 0 ε ∧ ∃ (K : Y.CapCollar r δ κ) (L : Layout K.collar)
      (Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier) (O : Y.sheet.Bulk → Set (ℝ × ℝ)),
      (∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p')) ∧
      (∀ p, IsFieldChart p (Φ p) (O p)) ∧
      (∀ i, ∀ p ∈ L.marks i, (L.piece i).part.HasColumns D p (Φ p) (O p)) ∧
      (∀ i, (L.piece i).part.HasTwists) ∧
      (∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i')) ∧
      (∀ b, L.carrier ∩ Y.capRegion c b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier ∧
        ∀ p, Y.sheet.bulkPt p ∉ Y.capRegion c b ∧ Disjoint (Φ p '' O p) (Y.capRegion c b)) ∧
      ∀ b, ∃ (W : Net.Disc Y.sheet.carrier)
        (P : Piece K.collar L.carrier (Y.capRegion c b) ∅
          (Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b))) W lineAngles),
        W.centrePt = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧
        W.carrier ⊆ Y.capRegion 0 b ∧
        (∀ j, W.rayCurve lineAngles j (P.a j) ∈ (𝓡∂ 2).boundary Y.sheet.carrier) ∧
        (∀ d, P.part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b))) ∧
        (∀ d, P.part.plaque d = Y.capDraw b ∘ poleSquare b) ∧
        (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
          P.part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2))) ∧
        P.part.image = (Y.capDraw b ∘ poleSquare b) '' unitSquare ∪
          (fun t => K.collar.point t (K.bottom b (π / 2))) '' Icc 0 (legTime b) ∧
        ∃ i, L.placed i = ⟨L.carrier, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)),
          Y.capRegion c b, ∅, 2, W, lineAngles, P⟩ := by
  classical
  obtain ⟨hε, hε1⟩ := hf.width
  obtain ⟨a, ha, ha1, haε, hbulk, hbdry⟩ := Y.exists_marks_off hf
  set c := a / 3 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨germ, chart, T, hchart, hgerm, hT⟩ :=
    Y.exists_trivalentNet_off hc (show 2 * c < a by linarith) ha1 haε hbulk hbdry
  set δ := min (c / 4) (1 / 200) with hδdef
  have hδ : δ ∈ Ioc (0 : ℝ) (1 / 200) := ⟨lt_min (by positivity) (by norm_num), min_le_right _ _⟩
  have hδc : 4 * δ ≤ c := by linarith [min_le_left (c / 4) (1 / 200 : ℝ)]
  have : Finite ↥(range Y.sheet.bulkPt) := (finite_range _).to_subtype
  obtain ⟨κ, K, hK⟩ := Y.exists_capCollar hf hr hδ (show 4 * δ < ε by linarith)
    (K := ⋃ p, (T.disc p).carrier) (isClosed_iUnion_of_finite fun p => (T.disc p).isClosed_carrier)
    (iUnion_subset fun p y hy => by
      rw [← (𝓡∂ 2).compl_boundary]
      exact (T.disc p).not_isBoundaryPoint (T.disc_off p) hy)
    fun b p hp hpδ h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact disjoint_left.1 ((hT b).2.2 q) hq ⟨p, ⟨hp.1, by linarith [hδ.1]⟩, rfl⟩
  have hsub : ∀ b, Y.capRegion 0 b ⊆ Y.capRegion c b := fun b =>
    image_mono fun p hp => ⟨hp.1, by linarith [hp.2]⟩
  have hGcap : ∀ b, T.carrier ∩ Y.capRegion 0 b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier := fun b =>
    (inter_subset_inter_right _ (hsub b)).trans (hT b).1
  -- the two poles as given places
  set pole : Bool → Y.sheet.Bdry := fun b => Y.bdryEquiv (Sum.inr b) with hpole
  have hsite : ∀ x : ↥(range pole), ∃ b, x.1 = pole b ∧
      ∃ (W : Net.Disc Y.sheet.carrier)
        (P : Piece K.collar T.carrier (Y.capRegion c b) ∅ (Y.sheet.bdryPt x.1) W lineAngles),
        W.centrePt = Y.sheet.bdryPt x.1 ∧ W.carrier ⊆ Y.capRegion 0 b ∧
        Net.IsStar T.carrier W lineAngles ∧
        (∀ j, W.rayCurve lineAngles j (P.a j) ∈ (𝓡∂ 2).boundary Y.sheet.carrier) ∧
        P.part.HasTwists ∧ (∀ d, P.part.kind d = .boundaryField x.1) ∧
        (∀ d, P.part.plaque d = Y.capDraw b ∘ poleSquare b) ∧
        (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
          P.part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2))) ∧
        P.part.image = (Y.capDraw b ∘ poleSquare b) '' unitSquare ∪
          (fun t => K.collar.point t (K.bottom b (π / 2))) '' Icc 0 (legTime b) := by
    rintro ⟨_, b, rfl⟩
    obtain ⟨W, P, h⟩ := K.exists_polePiece hr hδ.1 hf b T.net.boundary_subset (hGcap b)
    exact ⟨b, rfl, W, P.enlarge (hsub b), h⟩
  choose σ hσ W P hcen hW hstar hcut htw hkind hplaque hcore himage using hsite
  have hinj : Function.Injective pole := fun b b' h => Sum.inr_injective (Y.bdryEquiv.injective h)
  have hmem : ∀ {p : ℝ × ℝ} {b}, p ∈ unitDisc → 0 ≤ side b * p.2 → p ∈ discCap ε b :=
    fun {p b} h h' => ⟨h, by linarith⟩
  obtain ⟨L, Φ, O, h₁, h₂, h₃, h₄, hcar, hfree, -, hapart, -, -, hplaced⟩ := exists_layout_at D T
    hchart hgerm K.collar
    (fun q hq p h => hK q (hq.trans (by norm_num)) (mem_iUnion.2 ⟨p, h⟩))
    isClosed_empty (empty_subset _) (fun _ => disjoint_empty _) (empty_disjoint _)
    subsingleton_empty (empty_subset _) (empty_subset _) (fun _ h => absurd h (notMem_empty _))
    (S₀ := range pole) (fun x => Y.capRegion c (σ x))
    (fun x => Y.isClosed_capRegion (show c < ε by linarith) _)
    (fun x x' hne => disjoint_left.2 fun y ⟨p, hp, hpy⟩ ⟨q, hq, hqy⟩ => hne (Subtype.ext (by
      rw [hσ x, hσ x', (Y.cap_injective _ _ p q ⟨hp.1, by linarith [hp.2]⟩
        ⟨hq.1, by linarith [hq.2]⟩ (hpy.trans hqy.symm)).1])))
    (fun x => (hT _).2.1)
    (fun x p => ((hT _).2.2 p).symm)
    (fun x => disjoint_empty _)
    (fun x b' hb' => by
      obtain ⟨q | b, rfl⟩ := Y.bdryEquiv.surjective b'
      · obtain ⟨p, ⟨hp, hp0⟩, he⟩ := hb'
        exact absurd ⟨p, ⟨hp, by linarith⟩, he⟩ (hbdry q (σ x))
      · obtain ⟨p, ⟨hp, hp0⟩, he⟩ := hb'
        rw [(Y.bdry_new b).1] at he
        obtain ⟨hb, -⟩ := Y.cap_injective _ _ p (0, side b) ⟨hp, by linarith⟩ (hmem
          (show (0 : ℝ) ^ 2 + side b ^ 2 ≤ 1 by cases b <;> simp [side])
          (mul_self_nonneg _)) he
        exact ((hσ x).trans (congrArg pole hb)).symm)
    (fun x => by rw [inter_comm]; exact (hT _).1)
    W (fun _ => lineAngles) P hcen hstar (fun x => (hW x).trans (hsub _)) hcut htw
  refine ⟨c, δ, κ, hc, by linarith, ⟨hδ.1, by linarith⟩, K, L, Φ, O, h₁, h₂, h₃, h₄, hapart,
    fun b => ⟨by rw [hcar]; exact (hT b).1, fun p => ⟨fun h => hbulk p b ?_, ?_⟩⟩, fun b => ?_⟩
  · obtain ⟨q, hq, he⟩ := h
    exact ⟨q, ⟨hq.1, by linarith [hq.2]⟩, he⟩
  · obtain ⟨x, rfl⟩ : ∃ x, σ x = b :=
      ⟨⟨pole b, mem_range_self b⟩, (hinj (hσ ⟨pole b, mem_range_self b⟩)).symm⟩
    exact (hfree p).2 x
  · obtain ⟨x, rfl⟩ : ∃ x, σ x = b :=
      ⟨⟨pole b, mem_range_self b⟩, (hinj (hσ ⟨pole b, mem_range_self b⟩)).symm⟩
    rw [hcar, show Y.bdryEquiv (Sum.inr (σ x)) = x.1 from (hσ x).symm]
    exact ⟨W x, P x, hcen x, hW x, hcut x, hkind x, hplaque x, hcore x, himage x, hplaced x⟩

end IntervalCut

end DefectTQFT.FRS

end
