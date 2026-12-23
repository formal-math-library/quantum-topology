import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Collar.Proofs.StandardEnd
import Canon.CobordismSingularities.Proofs.Excision.StratumFrames

/-!
# The frames of a link on its double

At a fixed time a stratum of a link gives, at every point of its double, a label and the vectors
which the framing takes to the basis vectors at the folded point.  They are unique and move
continuously with the point; their positions are tangent to the compact double of the link.

## Main definitions

* `CobordismSingularities.Collar.linkPositions x j`: the positions of the stratum `j` of a link.
* `CobordismSingularities.Collar.IsLinkFrame x j e w`: the label and the frame at `e`.

## Main results

* `CobordismSingularities.Collar.exists_isLinkFrame`, `IsLinkFrame.unique`,
  `continuous_of_isLinkFrame`: they exist, are unique and are continuous.
* `CobordismSingularities.Collar.exists_linkDouble`: the compact double with their tangents.
-/

open Bundle Set Filter HigherBord
open CobordismSingularities.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-- The positions in `ℝ^∞` of the points of the stratum `j` of a link of the greatest
codimension. -/
def linkPositions (x : X.Label (Fin.last k).succ) (j : Fin (k + 1)) : Set (ℕ → ℝ) :=
  (fun z ↦ z.1.1.1) '' X.link (Fin.last k) x j

/-- The label and the frame of the stratum `j` of a link at the point `e` of its double, read at
the folded point at the time of the slice. -/
def IsLinkFrame (x : X.Label (Fin.last k).succ) (j : Fin (k + 1)) (e : ℕ → ℝ)
    (w : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Canon.Bordism.Ambient n)) : Prop :=
  IsFrameAt (X.link (Fin.last k) x j)
    ((fold (k - j) e, sliceTime n k, ExtSimplex.vertex 0) : TotalInf n 0) w

variable {x : X.Label (Fin.last k).succ} {j : Fin (k + 1)}

/-- A point of a link may be moved to the time of the slice. -/
theorem mem_linkPositions_iff (hx : X.IsLink (Fin.last k) x) (e : ℕ → ℝ) :
    e ∈ linkPositions x j ↔
      ((e, sliceTime n k, ExtSimplex.vertex 0) : TotalInf n 0) ∈
        graphPoints (X.link (Fin.last k) x j) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hearly, hinv⟩ := hx.2 j z hz
    refine ⟨_, hinv (sliceTime n k) (fun d hd ↦ ?_) ?_, ?_⟩
    · have hd' : (d : ℕ) < k := hd
      rw [(hearly d hd).1, sliceTime, if_neg (by omega)]
    · rw [mem_linkBox_iff]
      intro d
      unfold sliceTime
      simp only [Fin.val_last]
      split_ifs <;> norm_num
    · exact Prod.ext rfl (Prod.ext rfl (extSimplex_zero_eq _ _))
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, congrArg Prod.fst h⟩

/-- The frame is read over a point of the double. -/
theorem IsLinkFrame.fold_mem {e : ℕ → ℝ}
    {w : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Canon.Bordism.Ambient n)}
    (h : IsLinkFrame x j e w) : fold (k - j) e ∈ linkPositions x j := by
  obtain ⟨⟨z, hz, hzq, -⟩, -⟩ := h
  exact ⟨z, hz, congrArg Prod.fst hzq⟩

/-- The vectors beyond the dimension of the stratum vanish. -/
theorem IsLinkFrame.eq_zero {e : ℕ → ℝ}
    {w : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Canon.Bordism.Ambient n)}
    (h : IsLinkFrame x j e w) {d : Fin n} (hd : n - (j : ℕ) ≤ d) : w.2 d = 0 := by
  have := h.2 d
  rwa [dif_neg (not_lt.2 hd)] at this

/-- The frame at a point is unique. -/
theorem IsLinkFrame.unique (hx : X.IsLink (Fin.last k) x) {e : ℕ → ℝ}
    {w w' : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Canon.Bordism.Ambient n)}
    (h : IsLinkFrame x j e w) (h' : IsLinkFrame x j e w') : w = w' := by
  obtain ⟨r, σ, -, hσ⟩ := hx.1.1 j
  exact IsFrameAt.unique (hσ 0).2.2 h h'

/-- Over every point of the double there is a frame; its vectors are independent. -/
theorem exists_isLinkFrame (hx : X.IsLink (Fin.last k) x) {e : ℕ → ℝ}
    (he : fold (k - j) e ∈ linkPositions x j) :
    ∃ w, IsLinkFrame x j e w ∧ LinearIndependent ℝ fun d : Fin (n - (j : ℕ)) ↦
      w.2 (d.castLE (Nat.sub_le _ _)) := by
  obtain ⟨r, σ, -, hσ⟩ := hx.1.1 j
  obtain ⟨v, -, hv, hli⟩ := exists_frames (hσ 0).2.1 (hσ 0).2.2
  have hdouble := toInf_image_eq_foldPre (hσ 0).2.1 (hσ 0).2.2
  have hmem : ((e, sliceTime n k, ExtSimplex.vertex 0) : TotalInf n 0) ∈ Total.toInf '' (σ 0).M :=
    hdouble.symm ▸ (mem_linkPositions_iff hx _).1 he
  obtain ⟨y, hy, hye⟩ := hmem
  refine ⟨v ⟨y, hy⟩, ?_, ?_⟩
  · have h := hv ⟨y, hy⟩
    rw [toInf_foldPoint, hye] at h
    exact h
  · obtain ⟨u, hu, huv⟩ := hli ⟨y, hy⟩
    let L : verticalSpace (σ 0).M (foldPoint (k - j) y) →ₗ[ℝ] Canon.Bordism.Ambient n :=
      { toFun := fun q ↦ (extendZero r q.1.1, q.1.2)
        map_add' := fun q q' ↦ Prod.ext (funext fun p ↦ by
          simp only [extendZero, Submodule.coe_add, Prod.fst_add, Pi.add_apply]
          split <;> simp) rfl
        map_smul' := fun b q ↦ Prod.ext (funext fun p ↦ by
          simp only [extendZero, Submodule.coe_smul, Prod.smul_fst, Pi.smul_apply,
            RingHom.id_apply]
          split <;> simp) rfl }
    have hL : Function.Injective L := fun q q' h ↦ Subtype.ext
      (Prod.ext (extendZero_injective r (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    have hu' := hu.map' L (LinearMap.ker_eq_bot.2 hL)
    rwa [show (fun d : Fin (n - (j : ℕ)) ↦ (v ⟨y, hy⟩).2 (d.castLE (Nat.sub_le _ _))) = L ∘ u from
      funext fun d ↦ huv d (d.2.trans_le (Nat.sub_le _ _))]

/-- The vectors of a frame are independent. -/
theorem IsLinkFrame.linearIndependent (hx : X.IsLink (Fin.last k) x) {e : ℕ → ℝ}
    {w : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Canon.Bordism.Ambient n)}
    (h : IsLinkFrame x j e w) :
    LinearIndependent ℝ fun d : Fin (n - (j : ℕ)) ↦ w.2 (d.castLE (Nat.sub_le _ _)) := by
  obtain ⟨w', hw', hli⟩ := exists_isLinkFrame hx h.fold_mem
  exact hw'.unique hx h ▸ hli

/-- Frames along a continuous family of points of the double are continuous. -/
theorem continuous_of_isLinkFrame (hx : X.IsLink (Fin.last k) x) {Q : Type*} [TopologicalSpace Q]
    {e : Q → ℕ → ℝ} (he : Continuous e)
    {w : Q → WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Canon.Bordism.Ambient n)}
    (hw : ∀ q, IsLinkFrame x j (e q) (w q)) : Continuous w := by
  obtain ⟨r, σ, -, hσ⟩ := hx.1.1 j
  obtain ⟨v, hvc, hv, -⟩ := exists_frames (hσ 0).2.1 (hσ 0).2.2
  have hdouble := toInf_image_eq_foldPre (hσ 0).2.1 (hσ 0).2.2
  have hg : ∀ q, ∃ y ∈ (σ 0).M, y = ((fun p : Fin r ↦ e q p), sliceTime n k, ExtSimplex.vertex 0) ∧
      y.toInf = (e q, sliceTime n k, ExtSimplex.vertex 0) := fun q ↦ by
    have h : ((e q, sliceTime n k, ExtSimplex.vertex 0) : TotalInf n 0) ∈
        Total.toInf '' (σ 0).M :=
      hdouble.symm ▸ (mem_linkPositions_iff hx _).1 (hw q).fold_mem
    obtain ⟨y, hy, hye⟩ := h
    refine ⟨y, hy, Prod.ext (funext fun p ↦ ?_) (congrArg Prod.snd hye :), hye⟩
    have := congrFun (congrArg Prod.fst hye) (p : ℕ)
    simp only [Total.toInf, extendZero, dif_pos p.2] at this
    exact this
  choose y hy hye hyinf using hg
  let g : Q → (σ 0).M := fun q ↦ ⟨y q, hy q⟩
  have hgc : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    rw [funext hye]
    exact (continuous_pi fun (p : Fin r) ↦ (continuous_apply (p : ℕ)).comp he).prodMk
      continuous_const
  refine (hvc.comp hgc).congr fun q ↦ ?_
  refine IsLinkFrame.unique hx ?_ (hw q)
  have h := hv (g q)
  rw [toInf_foldPoint, hyinf q] at h
  exact h

/-- **The double of a link.** The points that fold into the stratum `j` are those of a compact
double of dimension `k - j`; the positions of the frame vectors are tangent to it at the folded
point and their times are those filled by a vector of `ℝ^(n-k)`. -/
theorem exists_linkDouble (hx : X.IsLink (Fin.last k) x) (hn : k < n) (j : Fin (k + 1)) :
    ∃ (r : ℕ) (P : PBordSimplex r (k - j) 0 ![] 0), IsCompact P.M ∧
      {e | fold (k - j) e ∈ linkPositions x j} = (fun b ↦ extendZero r b.1) '' P.M ∧
      ∀ e w, IsLinkFrame x j e w → ∀ d : Fin n, ∃ b ∈ P.M, extendZero r b.1 = fold (k - j) e ∧
        ∃ vE ∈ verticalSpace P.M b, ∃ u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)),
          w.2 d = (extendZero r vE.1, slots k u) := by
  obtain ⟨r, P, hP⟩ := exists_linkPiece_link X (Fin.last k) x hx hn j
  refine ⟨r, P.toPBord, P.isCompact, Set.ext fun e ↦ ⟨?_, ?_⟩, fun e w hw d ↦ ?_⟩
  · rintro ⟨z, hz, hze⟩
    rw [hP] at hz
    obtain ⟨⟨q, u, h1, -⟩, -⟩ := hz
    have hcoord : ∀ p, extendZero r q.1.1.1 p = fold (k - j) e p :=
      fun p ↦ congrFun (h1.symm.trans hze) p
    refine ⟨(fun p : Fin r ↦ e p, q.1.1.2), mem_of_abs_eq P.isSymmetric q.2.1.1 _
      (fun p hp ↦ ?_) (fun p ↦ ?_), funext fun p ↦ ?_⟩
    · have := hcoord p
      simp only [fold, extendZero, dif_pos p.2, Fin.eta] at this
      rw [this, if_neg]
      exact not_lt.2 hp
    · have := hcoord p
      simp only [fold, extendZero, dif_pos p.2, Fin.eta] at this
      rw [this]
      split_ifs <;> simp
    · show extendZero r _ p = e p
      by_cases hp : p < r
      · exact dif_pos hp
      · have := hcoord p
        simp only [fold, extendZero, dif_neg hp] at this ⊢
        split_ifs at this
        · exact (abs_eq_zero.1 this.symm).symm
        · exact this
  · rintro ⟨b, hb, rfl⟩
    let b' : Total r 0 0 := foldPoint (k - j) b
    have hb' : b' ∈ P.toPBord.M :=
      mem_of_abs_eq P.isSymmetric hb _ (fun p hp ↦ if_neg (not_lt.2 hp)) fun p ↦ by
        split_ifs <;> simp
    let q : orthantBundle P.toPBord.M (k - j) :=
      ⟨(b', 0), ⟨hb', Submodule.zero_mem _⟩, fun p hp ↦ by
        have hp' : (p : ℕ) < k - j := hp
        simp [b', foldPoint, hp']⟩
    let z : StratumGraph n j (X.Label j.castSucc) 0 :=
      (((extendZero r b'.1, sliceTime n k, ExtSimplex.vertex 0),
        (extendZero r (0 : Fin r → ℝ), slots k (0 : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))))),
        P.total q 0)
    refine ⟨z, ?_, ?_⟩
    · rw [hP]
      refine ⟨⟨q, 0, rfl, rfl, rfl, rfl⟩, fun a ha ↦ ?_, ?_⟩
      · have ha' : (a : ℕ) < k := ha
        simp [z, sliceTime, show (a : ℕ) ≠ k by omega]
      · rw [mem_linkBox_iff]
        intro a
        simp only [sliceTime, Fin.val_last]
        split_ifs <;> norm_num
    · exact congrArg Prod.fst (toInf_foldPoint (k - j) b)
  · by_cases hd : (d : ℕ) < n - (j : ℕ)
    · have h := hw.2 d
      rw [dif_pos hd, hP] at h
      obtain ⟨⟨q, u, h1, h2, h3, -⟩, -⟩ := h
      exact ⟨q.1.1, q.2.1.1, h1.symm, q.1.2, q.2.1.2, u, Prod.ext h2 h3⟩
    · obtain ⟨z, hz, hze, -⟩ := hw.1
      rw [hP] at hz
      obtain ⟨⟨q, u, h1, -⟩, -⟩ := hz
      refine ⟨q.1.1, q.2.1.1, h1.symm.trans (congrArg Prod.fst hze), 0, Submodule.zero_mem _, 0,
        (hw.eq_zero (not_lt.1 hd)).trans (Prod.ext (funext fun p ↦ by simp [extendZero])
          (funext fun i ↦ by simp [slots]))⟩

end CobordismSingularities.Collar
