import Canon.Bridge.Proofs.SpinModular.Plumbing.ChainStep
import Canon.Bridge.Proofs.SpinModular.Plumbing.Unknot
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.FurtherNotions.PlumbingWRT.SpaceTube
import Canon.Lemmas.FurtherNotions.PlumbingWRT.TreeProduct

/-!
# The coloured link of a tree

The link of a tree is built by adding one meridian at a time.  With framing numbers zero and its
components run in suitable directions, the value of the coloured link is a product of dimensions
over the vertices and of values of Hopf links over the edges.

## Main results

* `Canon.RibbonValue.exists_zeroFramedValue_eq_prod`: the value along the numbering.
* `Canon.RibbonValue.exists_zeroFramedValue_of_isChainedLink`: the value for the tree.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff

namespace Canon.RibbonValue

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The meridians of a tube are those of a tube of the link with some components reversed. -/
private theorem exists_tube_reorient {n : ℕ} {L : Knot.Link (𝓡 3) E3 n} (T : Knot.Tube L)
    (ε : Fin n → Bool) :
    ∃ T' : Knot.Tube (L.reorient ε), ∀ j, (T'.meridian j).carrier = (T.meridian j).carrier := by
  refine ⟨(T.relabel (.refl _) ε).copy _ fun _ _ => rfl, fun j => ?_⟩
  rw [FurtherTheory.carrier_knot, FurtherTheory.carrier_knot]
  have hflip : Surjective (Knot.Link.flip (ε j)) :=
    (Involutive.surjective (Knot.Link.flip_flip (ε j)))
  refine Eq.trans (congrArg range (funext fun t => ?_)) (hflip.range_comp ((T.meridian j) 0))
  show T j (Knot.Tube.flipCLE (ε j) (0, Complex.exp (t * Complex.I))) =
    T j (0, Complex.exp (Knot.Link.flip (ε j) t * Complex.I))
  cases ε j
  · rfl
  · simp [Knot.Link.flip, ← Complex.exp_conj]

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- **The value along the numbering.** -/
theorem exists_zeroFramedValue_eq_prod {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (h0 : (L.component 0).IsotopicB Knot.unknot.toSphere) (p : (b : Fin m) → Fin (b.val + 1))
    (T : (b : Fin m) → Knot.Tube (L.sublink (Fin.castLEEmb (Nat.succ_le_succ b.isLt.le))))
    (hT : ∀ b, (L.component b.succ).carrier = ((T b).meridian (p b)).carrier)
    {K : Knot.Link (𝓡 3) E3 (m + 1)} (hK : K.toSphere.IsotopicB L) :
    ∃ ε : Fin (m + 1) → Bool, ∀ (c : Fin (m + 1) → C) [∀ i, HasScalarEnd_o k (c i)],
      zeroFramedValue (K.reorient ε) k c *
          ∏ b, qdim k (c ((p b).castLE (Nat.succ_le_succ b.isLt.le))) =
        qdim k (c 0) *
          ∏ b, hopfLinkScalar k (c ((p b).castLE (Nat.succ_le_succ b.isLt.le))) (c b.succ) := by
  induction m with
  | zero =>
    refine ⟨fun _ => false, fun c hs => ?_⟩
    have hL : L.component 0 = L := Knot.Link.ext fun i t => by
      rw [Subsingleton.elim i 0]
      rfl
    rw [hL] at h0
    rw [Knot.Link.reorient_false, zeroFramedValue_of_isotopicB_unknot
      (Knot.Link.isotopic_of_isotopic_toSphere (hK.trans h0))]
    simp
  | succ m ih =>
    obtain ⟨K₁, S, hK₁, -, hc⟩ := FurtherNotions.PlumbingWRT.exists_tube_space (n := m + 1)
      ((T (Fin.last m)).copy (L.sublink Fin.castSuccEmb) fun _ _ => rfl) (p (Fin.last m))
      (hT (Fin.last m))
    obtain ⟨ε', hε'⟩ := ih (L := L.sublink Fin.castSuccEmb) h0 (fun b => p b.castSucc)
      (fun b => (T b.castSucc).copy _ fun _ _ => rfl) (fun b => hT b.castSucc)
      (K := K₁.sublink Fin.castSuccEmb) (hK₁.sublink Fin.castSuccEmb)
    -- the earlier components in their directions
    let δ : Bool → Fin (m + 2) → Bool := fun b => Fin.lastCases b ε'
    have hδl : ∀ b, δ b (Fin.last (m + 1)) = b := fun b => Fin.lastCases_last
    have hδc : ∀ b (i : Fin (m + 1)), δ b i.castSucc = ε' i := fun b i => Fin.lastCases_castSucc i
    set K₂ := K₁.reorient (δ false)
    have hsub : K₂.sublink Fin.castSuccEmb = (K₁.sublink Fin.castSuccEmb).reorient ε' :=
      Knot.Link.ext fun i t => congrArg (fun b => K₁ i.castSucc (Knot.Link.flip b t)) (hδc false i)
    have hlast : K₂.component (Fin.last (m + 1)) = K₁.component (Fin.last (m + 1)) :=
      Knot.Link.ext fun i t =>
        congrArg (fun b => K₁ (Fin.last (m + 1)) (Knot.Link.flip b t)) (hδl false)
    obtain ⟨S', hS'⟩ := exists_tube_reorient S ε'
    obtain ⟨b, hb⟩ := exists_zeroFramedValue_mul_qdim k C (K := K₂)
      (S'.copy (K₂.sublink Fin.castSuccEmb) fun i t => by rw [hsub]) (p (Fin.last m))
      (hlast ▸ hc.trans (hS' _).symm)
    have hr : K₂.reorient (Fin.lastCases b fun _ => false) = K₁.reorient (δ b) := by
      rw [Knot.Link.reorient_reorient]
      refine congrArg K₁.reorient (funext (Fin.lastCases ?_ fun i => ?_))
      · rw [hδl, hδl, Fin.lastCases_last, Bool.false_xor]
      · rw [hδc, hδc, Fin.lastCases_castSucc, Bool.xor_false]
    refine ⟨δ b, fun c hs => ?_⟩
    have h1 := hb c
    have h2 := hε' fun i => c i.castSucc
    rw [hr, hsub] at h1
    have h3 : zeroFramedValue (K.reorient (δ b)) k c = zeroFramedValue (K₁.reorient (δ b)) k c :=
      zeroFramedValue_eq_of_isotopicB
        ((Knot.Link.isotopic_of_isotopic_toSphere (hK.trans hK₁.symm)).reorient (δ b)) c
    have key : ∀ {X Y P H q h d : k}, X * q = h * Y → Y * P = d * H →
        X * (P * q) = d * (H * h) := fun {X Y P H q h d} e₁ e₂ => by
      linear_combination P * e₁ + h * e₂
    rw [h3, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact key h1 h2

open Classical in
/-- **The coloured link of a tree.** -/
theorem exists_zeroFramedValue_of_isChainedLink {n : ℕ} {G : SimpleGraph (Fin n)}
    {K : Knot.Link (𝓡 3) E3 n} (h : Plumbing.IsChainedLink G K.toSphere) :
    ∃ ε : Fin n → Bool, ∀ (c : Fin n → C) [∀ i, HasScalarEnd_o k (c i)],
      zeroFramedValue (K.reorient ε) k c * ∏ v, qdim k (c v) ^ (G.neighborSet v).ncard =
        (∏ v, qdim k (c v)) *
          ∏ u, ∏ v, if u < v ∧ G.Adj u v then hopfLinkScalar k (c u) (c v) else 1 := by
  obtain ⟨hG, L', σ, hiso, hstep⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    have := hG.connected.nonempty
    exact Nat.exists_eq_succ_of_ne_zero (Fin.pos (Classical.arbitrary (Fin n))).ne'
  choose T p hadj hT using fun b : Fin m => (hstep b.succ).2 (Nat.succ_ne_zero _)
  obtain ⟨ε, hε⟩ := exists_zeroFramedValue_eq_prod k C (L := L'.reindex σ) ((hstep 0).1 rfl) p
    (fun b => (T b).copy _ fun _ _ => rfl) hT (K := K.reindex σ) (hiso.sublink σ.toEmbedding)
  refine ⟨ε ∘ σ.symm, fun c hs => ?_⟩
  have hr : (K.reindex σ).reorient ε = (K.reorient (ε ∘ σ.symm)).reindex σ :=
    Knot.Link.ext fun i t => congrArg (fun j => K (σ i) (Knot.Link.flip (ε j) t))
      (σ.symm_apply_apply i).symm
  have hsσ : ∀ i, HasScalarEnd_o k ((c ∘ σ) i) := fun i => hs (σ i)
  have h1 := hε (c ∘ σ)
  rw [hr, zeroFramedValue_reindex σ c] at h1
  have hp : ∀ b, ((p b).castLE (Nat.succ_le_succ b.isLt.le)).val ≤ b.val := fun b =>
    Nat.lt_succ_iff.1 (p b).isLt
  rw [FurtherNotions.PlumbingWRT.prod_pow_ncard_neighborSet,
    FurtherNotions.PlumbingWRT.prod_edges_eq_prod_parents hG σ _ hp hadj
      (fun u v => qdim k (c u) * qdim k (c v)) fun u v => mul_comm _ _,
    FurtherNotions.PlumbingWRT.prod_edges_eq_prod_parents hG σ _ hp hadj
      (fun u v => hopfLinkScalar k (c u) (c v)) fun u v => hopfLinkScalar_comm _ _,
    ← Equiv.prod_comp σ fun v => qdim k (c v), Fin.prod_univ_succ, Finset.prod_mul_distrib]
  have key : ∀ {X P Q H d : k}, X * P = d * H → X * (P * Q) = d * Q * H := fun {X P Q H d} e => by
    linear_combination Q * e
  exact key h1

end Canon.RibbonValue

end
