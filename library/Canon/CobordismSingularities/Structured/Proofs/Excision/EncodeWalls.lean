import Canon.CobordismSingularities.Proofs.Excision.SplitCoords
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRep

/-!
# The walls of a tuple over its points

Over a point of the stratum `i + 1` the identifications of the walls read through the vectors of a
representative are wall maps: their offsets use the coordinates of the link alone, as the points
of a wall are points of the shallower strata.  Near a corner of a link they move with the radial
coordinate, as there the link is a collar and the identifications are nested.

## Main results

* `CobordismSingularities.Structured.Excision.IsRepAt.isWalls`: the walls over a point.
* `CobordismSingularities.Structured.Excision.IsRepAt.eq_zero_of_radial`: zero on the radial
  vector.
* `CobordismSingularities.Structured.Excision.IsRepAt.walls_at_corner`: the walls at a corner.
* `CobordismSingularities.Structured.Excision.exists_isTranslated`: the walls near corners.
-/

open Bundle Set Filter HigherBord Canon Canon.Bordism
open CobordismSingularities.Collar (sliceTime)
open CobordismSingularities.Excision (mem_range_linkBody)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k}

/-- A coordinate of a shallower stratum is one of the stratum `i + 1`, the radial coordinate of
its wall or one of its links. -/
theorem mem_stratumCoords_cases {i j x : ℕ} (hi : i < k)
    (hx : x ∈ stratumCoords k j) :
    x ∈ stratumCoords k (i + 1) ∨ x = radialCoord k i ∨ x ∈ range (linkCoord k i) := by
  rcases hx with hx | ⟨hxk, -⟩
  · unfold radialCoord
    by_cases h₁ : x < k - (i + 1)
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : x = k - (i + 1)
    · exact Or.inr (Or.inl h₂)
    refine Or.inr (Or.inr ?_)
    by_cases h₃ : x < k
    · exact ⟨x - (k - i), by rw [linkCoord_of_lt (by omega)]; omega⟩
    · omega
  · by_cases hd : 2 ^ (i + 1) ∣ x - k + 1
    · exact Or.inl (Or.inr ⟨hxk, hd⟩)
    obtain ⟨q, hq⟩ := mem_range_linkBody.2 hd
    refine Or.inr (Or.inr ⟨i + q, ?_⟩)
    rw [linkCoord_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hq]
    omega

/-- The span of rotated vectors is that of the vectors. -/
theorem span_range_padSMul_le {c : ℕ} (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ)
    (v : Fin n → Canon.Bordism.Ambient n) :
    Submodule.span ℝ (range (padSMul g v)) ≤ Submodule.span ℝ (range v) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨d, rfl⟩
  unfold padSMul
  split_ifs with hd
  · exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self _))
  · exact Submodule.subset_span (mem_range_self _)

/-- An identification of a wall is a graph. -/
theorem eq_of_mem_walls (p : X.Tuple m K l) {i : Fin k} {jj : Fin ((i : ℕ) + 1)} {β : Fin m}
    {x : FamilyVector n l × PointVector} {y y' : PointVector} (h : (x, y) ∈ p.walls i jj β)
    (h' : (x, y') ∈ p.walls i jj β) : y = y' := by
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i jj β
  change _ ∈ p.1.2.2 i jj β at h h'
  rw [hW] at h h'
  obtain ⟨a, -, ha⟩ := h
  obtain ⟨b, -, hb⟩ := h'
  exact (congrArg Prod.snd ha :).symm.trans ((congrArg ι ((congrArg Prod.fst ha :).trans
    (congrArg Prod.fst hb :).symm)).trans (congrArg Prod.snd hb :))

variable {p : X.Tuple m K l} {β : Fin m} {q : TotalInf n l} {i : Fin k}
  {r : StratumRep (ofShape X) i.succ} {jj : Fin ((i : ℕ) + 1)}

/-- Where the identification of a wall is defined over a combination at a point. -/
theorem IsRepAt.mem_wallDomain_iff (h : IsRepAt p β i.succ q r)
    (a : Fin (n - (i.succ : ℕ)) → ℝ) (y : PointVector) :
    ((q, frameComb (i.succ : ℕ) r.vec a), y) ∈ X.wallDomain i jj (p.strata i.succ β) ↔
      ∃ zE ∈ X.link i jj, zE.1.2.2.proj = (labelOf X r).proj ∧ zE.1.1 = y := by
  constructor
  · rintro ⟨zS, hS, zE, hE, hproj, he⟩
    obtain ⟨a', -, hb⟩ := (h.mem_strata_iff (frameComb (i.succ : ℕ) r.vec a) zS.2).1 (by
      rw [show (q, frameComb (i.succ : ℕ) r.vec a) = zS.1 from congrArg Prod.fst he]
      exact hS)
    exact ⟨zE, hE, hproj.trans (congrArg TotalSpace.proj hb),
      (congrArg Prod.snd he).symm⟩
  · rintro ⟨zE, hE, hproj, rfl⟩
    exact ⟨((q, frameComb (i.succ : ℕ) r.vec a),
      ⟨(labelOf X r).proj, ∑ d, a d • (labelOf X r).basis d⟩),
      (h.mem_strata_iff _ _).2 ⟨a, rfl, rfl⟩, zE, hE, hproj, rfl⟩

/-- The walls are defined at the vectors over the points of the links. -/
theorem IsRepAt.exists_mem_walls_iff (hk : k ≤ n) (hf : X.IsLinkFibre i r.frame)
    (h : IsRepAt p β i.succ q r) (jj : Fin ((i : ℕ) + 1)) (e : ℕ → ℝ)
    (U : Canon.Bordism.Ambient n) :
    (∃ o, ((e, U), o) ∈ r.walls jj) ↔
      ∃ R, (e, R) ∈ (ofShape X).link i r.frame jj ∧ U ∈ Submodule.span ℝ (range R.vec) := by
  refine Iff.trans ?_ (exists_span_fibreLink_iff hf (i.isLt.trans_le hk)).symm
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i jj β
  change p.walls i jj β = _ at hW
  constructor
  · rintro ⟨⟨pt, V⟩, ho⟩
    obtain ⟨jj', hjj, hlow, hw⟩ := h.mem_walls_iff.1 ho
    obtain rfl : jj = jj' := (Fin.ext hjj).symm
    rw [hW] at hw
    obtain ⟨x, hx, he⟩ := hw
    obtain rfl := (congrArg Prod.fst he :)
    exact ⟨hlow, (h.mem_wallDomain_iff _ _).1 hx⟩
  · rintro ⟨hlow, zE, hE, hp, he⟩
    let hh := frameComb (i.succ : ℕ) r.vec (highPart (i.succ : ℕ) U.2)
    refine ⟨((ι ((q, hh), (e, U.1))).1 - q.1, (ι ((q, hh), (e, U.1))).2 - hh.1),
      h.mem_walls_iff.2 ⟨jj, rfl, hlow, ?_⟩⟩
    rw [hW]
    refine ⟨((q, hh), (e, U.1)), (h.mem_wallDomain_iff _ _).2 ⟨zE, hE, hp, he⟩, Prod.ext rfl ?_⟩
    exact Prod.ext (add_sub_cancel _ _).symm (add_sub_cancel _ _).symm

/-- The points of a wall are points of the shallower stratum: so offsets use the coordinates of
the link. -/
theorem IsRepAt.walls_support (hk : k ≤ n) (hf : X.IsLinkFibre i r.frame)
    (h : IsRepAt p β i.succ q r) {j : ℕ} {e pt V : ℕ → ℝ} {U : Canon.Bordism.Ambient n}
    (hw : ((e, U), (pt, V)) ∈ r.walls j) {x : ℕ} (hx : x ∉ range (linkCoord k i)) :
    pt x = 0 ∧ V x = 0 := by
  obtain ⟨jj, rfl, hlow, hW⟩ := h.mem_walls_iff.1 hw
  obtain ⟨R, hR, hU⟩ := (h.exists_mem_walls_iff hk hf jj e U).1 ⟨_, hw⟩
  obtain ⟨-, val, hval⟩ := exists_link_of_mem_span (i.isLt.trans_le hk) hR hU
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.1 i jj β
  obtain ⟨ι, hι, -, -, hproj, -⟩ := p.2.2.2.1 i jj β
  let hh := frameComb (i.succ : ℕ) r.vec (highPart (i.succ : ℕ) U.2)
  let b := U.2 ⟨i, i.isLt.trans_le hk⟩
  have hmem := hW
  change _ ∈ p.1.2.2 i jj β at hmem
  rw [hι] at hmem
  obtain ⟨s, hs, he⟩ := hmem
  obtain rfl := (congrArg Prod.fst he :)
  obtain ⟨hind₁, hind₂, hrad₁, hrad₂⟩ := hproj _ hs
  rw [show ι ((q, hh), (e, U.1)) = (q.1 + pt, hh.1 + V) from congrArg Prod.snd he]
    at hind₁ hind₂ hrad₁ hrad₂
  dsimp only at hind₁ hind₂ hrad₁ hrad₂
  let z : X.Graph (jj.castLE (Nat.succ_le_succ i.isLt.le)) l :=
    (((Pi.single (radialCoord k i) 0 + (q.1 + pt), q.2),
      (Pi.single (radialCoord k i) b + (hh.1 + V), hh.2)), val)
  have hz : z ∈ p.strata (jj.castLE (Nat.succ_le_succ i.isLt.le)) β := by
    refine (hε z ?_).2 ⟨((q, hh), ⟨(labelOf X r).proj,
      ∑ d, highPart (i.succ : ℕ) U.2 d • (labelOf X r).basis d⟩),
      (h.mem_strata_iff _ _).2 ⟨_, rfl, rfl⟩, _, hval, _, hW, 0, b, le_rfl, rfl, rfl, rfl, rfl⟩
    show (Pi.single (radialCoord k i) (0 : ℝ) : ℕ → ℝ) (radialCoord k i) +
      (q.1 + pt) (radialCoord k i) < ε q.2
    rw [hrad₁, Pi.single_eq_same, add_zero]
    exact hpos _ h.mem_box
  have hnot : ∀ {x}, x ∈ stratumCoords k ((i : ℕ) + 1) → ∀ {s : ℕ → ℝ} {o : ℕ → ℝ},
      (stratumCoords k ((i : ℕ) + 1)).indicator (s + o) = s → o x = 0 := fun {x} hx {s o} hso ↦ by
    have := congrFun hso x
    rwa [indicator_of_mem hx, Pi.add_apply, add_eq_left] at this
  by_cases hx₁ : x ∈ stratumCoords k ((i : ℕ) + 1)
  · exact ⟨hnot hx₁ hind₁, hnot hx₁ hind₂⟩
  have hq : q.1 x = 0 := (h.support hx₁).1
  have hh0 : hh.1 x = 0 := h.frameComb_apply_eq_zero hx₁ _
  by_cases hx₂ : x = radialCoord k i
  · subst hx₂
    simp only [Pi.add_apply, hq, hh0, zero_add] at hrad₁ hrad₂
    exact ⟨hrad₁, hrad₂⟩
  have hsup := p.2.2.1 _ β z hz x fun hxj ↦
    (mem_stratumCoords_cases i.isLt hxj).elim hx₁
      fun h' ↦ h'.elim hx₂ hx
  simpa [z, Pi.single_eq_of_ne hx₂, hq, hh0] using hsup

/-- **The walls over a point are wall maps.** -/
theorem IsRepAt.isWalls (hk : k ≤ n) (hf : X.IsLinkFibre i r.frame)
    (h : IsRepAt p β i.succ q r) : IsWalls i r := by
  have hin : (i : ℕ) < n := i.isLt.trans_le hk
  -- linear combinations of vectors over one point of a link are vectors over it
  have hadd : ∀ (jj : Fin ((i : ℕ) + 1)) e U U' (b b' : ℝ),
      (∃ o, ((e, U), o) ∈ r.walls jj) → (∃ o, ((e, U'), o) ∈ r.walls jj) →
        ∃ o, ((e, b • U + b' • U'), o) ∈ r.walls jj := fun jj e U U' b b' hU hU' ↦ by
    obtain ⟨R, hR, hRU⟩ := (h.exists_mem_walls_iff hk hf jj e U).1 hU
    obtain ⟨R', hR', hRU'⟩ := (h.exists_mem_walls_iff hk hf jj e U').1 hU'
    obtain ⟨g, rfl⟩ := exists_smul_fibreLink hf hR hR'
    exact (h.exists_mem_walls_iff hk hf jj e _).2 ⟨R, hR, Submodule.add_mem _
      (Submodule.smul_mem _ _ hRU) (Submodule.smul_mem _ _ (span_range_padSMul_le g R.vec hRU'))⟩
  -- and the offsets combine accordingly
  have hcomb : ∀ j e U U' (pt V V' : ℕ → ℝ) (b b' : ℝ), ((e, U), (pt, V)) ∈ r.walls j →
      ((e, U'), (pt, V')) ∈ r.walls j →
        ((e, b • U + b' • U'), (pt, b • V + b' • V')) ∈ r.walls j := by
    intro j e U U' pt V V' b b' hw hw'
    obtain ⟨jj, rfl, -, hW⟩ := h.mem_walls_iff.1 hw
    obtain ⟨jj', hjj, -, hW'⟩ := h.mem_walls_iff.1 hw'
    obtain rfl : jj = jj' := (Fin.ext hjj).symm
    obtain ⟨⟨pt'', V''⟩, hw''⟩ := hadd jj e U U' b b' ⟨_, hw⟩ ⟨_, hw'⟩
    obtain ⟨jj'', hjj'', -, hW''⟩ := h.mem_walls_iff.1 hw''
    obtain rfl : jj = jj'' := (Fin.ext hjj'').symm
    obtain ⟨ι, hι, -, -, -, hpt, hlin, -⟩ := p.2.2.2.1 i jj β
    obtain ⟨L, hL⟩ := hlin q e
    change _ ∈ p.1.2.2 i jj β at hW hW' hW''
    rw [hι] at hW hW' hW''
    obtain ⟨x, hx, he⟩ := hW
    obtain ⟨x', hx', he'⟩ := hW'
    obtain ⟨x'', hx'', he''⟩ := hW''
    obtain rfl := (congrArg Prod.fst he :)
    obtain rfl := (congrArg Prod.fst he' :)
    obtain rfl := (congrArg Prod.fst he'' :)
    have he₂ := congrArg (fun y ↦ y.2.2) he
    have he₂' := congrArg (fun y ↦ y.2.2) he'
    have he₂'' := congrArg (fun y ↦ y.2.2) he''
    simp only [hL _ hx rfl rfl, hL _ hx' rfl rfl, hL _ hx'' rfl rfl] at he₂ he₂' he₂''
    have hpt' : pt'' = pt := add_left_cancel ((congrArg (fun y ↦ y.2.1) he'' :).symm.trans
      ((hpt _ hx'' _ hx rfl rfl).trans (congrArg (fun y ↦ y.2.1) he :)))
    let A := frameComb (n := n) (i.succ : ℕ) r.vec
    have hA : A (highPart (i.succ : ℕ) (b • U + b' • U').2) =
        b • A (highPart (i.succ : ℕ) U.2) + b' • A (highPart (i.succ : ℕ) U'.2) := by
      rw [← map_smul, ← map_smul, ← map_add]
      rfl
    have hV : V'' = b • V + b' • V' := by
      refine add_left_cancel (a := (A (highPart (i.succ : ℕ) (b • U + b' • U').2)).1)
        (he₂''.symm.trans ?_)
      show L (A _, b • U.1 + b' • U'.1) = _
      rw [hA, show ((b • A (highPart (i.succ : ℕ) U.2) + b' • A (highPart (i.succ : ℕ) U'.2),
        b • U.1 + b' • U'.1) : Canon.Bordism.Ambient n × (ℕ → ℝ)) =
          b • (A (highPart (i.succ : ℕ) U.2), U.1) + b' • (A (highPart (i.succ : ℕ) U'.2), U'.1)
        from rfl, map_add, map_smul, map_smul, he₂, he₂']
      show _ = (b • A (highPart (i.succ : ℕ) U.2) + b' • A (highPart (i.succ : ℕ) U'.2)).1 + _
      simp only [smul_add, Prod.fst_add, Prod.smul_fst]
      abel
    rwa [hpt', hV] at hw''
  refine ⟨?_, ?_, fun j e U ↦ h.exists_mem_walls_iff hk hf j e U, fun j hj ↦ ?_,
    fun j e U U' pt V V' hw hw' ↦ ?_, fun j e U pt V b hw ↦ ?_,
    fun j e U U' pt pt' V V' hw hw' ↦ ?_, fun j w hw x hx ↦ h.walls_support hk hf hw hx⟩
  · rintro j ⟨⟨e, U⟩, pt, V⟩ hw ⟨⟨e', U'⟩, pt', V'⟩ hw' he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    obtain ⟨jj, rfl, -, hW⟩ := h.mem_walls_iff.1 hw
    obtain ⟨jj', hjj, -, hW'⟩ := h.mem_walls_iff.1 hw'
    obtain rfl : jj = jj' := (Fin.ext hjj).symm
    have := eq_of_mem_walls p hW hW'
    simp only [Prod.ext_iff, add_right_inj] at this
    exact Prod.ext this.1 this.2
  · rintro j ⟨⟨e, U⟩, pt, V⟩ hw ⟨⟨e', U'⟩, pt', V'⟩ hw' ho hU
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho
    obtain ⟨jj, rfl, -, hW⟩ := h.mem_walls_iff.1 hw
    obtain ⟨jj', hjj, -, hW'⟩ := h.mem_walls_iff.1 hw'
    obtain rfl : jj = jj' := (Fin.ext hjj).symm
    change U.2 = U'.2 at hU
    rw [← hU] at hW'
    obtain ⟨ι, hι, -, hinj, -⟩ := p.2.2.2.1 i jj β
    change _ ∈ p.1.2.2 i jj β at hW hW'
    rw [hι] at hW hW'
    obtain ⟨x, hx, he⟩ := hW
    obtain ⟨x', hx', he'⟩ := hW'
    obtain rfl := (congrArg Prod.fst he :)
    obtain rfl := (congrArg Prod.fst he' :)
    have hxx := hinj hx hx' (Prod.ext ((congrArg Prod.snd he :).trans
      (congrArg Prod.snd he' :).symm) rfl)
    exact Prod.ext (congrArg (fun y ↦ y.2.1) hxx :)
      (Prod.ext (congrArg (fun y ↦ y.2.2) hxx :) hU)
  · refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
    obtain ⟨jj, rfl, -⟩ := h.mem_walls_iff (e := w.1.1) (U := w.1.2) (pt := w.2.1) (V := w.2.2)
      |>.1 hw
    exact absurd jj.isLt (by omega)
  · simpa using hcomb j e U U' pt V V' 1 1 hw hw'
  · simpa using hcomb j e U U pt V V b 0 hw hw
  · obtain ⟨jj, rfl, -, hW⟩ := h.mem_walls_iff.1 hw
    obtain ⟨jj', hjj, -, hW'⟩ := h.mem_walls_iff.1 hw'
    obtain rfl : jj = jj' := (Fin.ext hjj).symm
    obtain ⟨ι, hι, -, -, -, hpt, -⟩ := p.2.2.2.1 i jj β
    change _ ∈ p.1.2.2 i jj β at hW hW'
    rw [hι] at hW hW'
    obtain ⟨x, hx, he⟩ := hW
    obtain ⟨x', hx', he'⟩ := hW'
    obtain rfl := (congrArg Prod.fst he :)
    obtain rfl := (congrArg Prod.fst he' :)
    exact add_left_cancel ((congrArg (fun y ↦ y.2.1) he :).symm.trans
      ((hpt _ hx _ hx' rfl rfl).trans (congrArg (fun y ↦ y.2.1) he' :)))

/-- The walls are zero on the radial vector. -/
theorem IsRepAt.eq_zero_of_radial (h : IsRepAt p β i.succ q r) {j : ℕ} {e pt V : ℕ → ℝ}
    {a : Fin n → ℝ} (ha : ∀ d : Fin n, (d : ℕ) ≠ i → a d = 0)
    (hw : ((e, (0, a)), (pt, V)) ∈ r.walls j) : V = 0 := by
  obtain ⟨jj, rfl, -, hW⟩ := h.mem_walls_iff.1 hw
  obtain ⟨ι, hι, -, -, -, -, hlin, -⟩ := p.2.2.2.1 i jj β
  obtain ⟨L, hL⟩ := hlin q e
  change _ ∈ p.1.2.2 i jj β at hW
  rw [hι] at hW
  obtain ⟨x, hx, he⟩ := hW
  obtain rfl := (congrArg Prod.fst he :)
  have h0 : highPart (i.succ : ℕ) a = 0 :=
    funext fun d ↦ ha _ (show (d : ℕ) + (i.succ : ℕ) ≠ i by simp; omega)
  have he₂ := (hL _ hx rfl rfl).symm.trans (congrArg (fun y ↦ y.2.2) he :)
  simp only [h0, map_zero] at he₂
  rw [show ((0 : Canon.Bordism.Ambient n), (0 : ℕ → ℝ)) = 0 from rfl, map_zero] at he₂
  simpa using he₂.symm

/-- **At the corners of the links** the offsets of the walls of a representative are on the
corner, and below the width `ε` of agreement the walls move with the radial coordinate. -/
theorem IsRepAt.walls_at_corner (hk : k ≤ n) (hf : X.IsLinkFibre i r.frame)
    (h : IsRepAt p β i.succ q r) {i' : Fin (i : ℕ)} {j₁ : Fin ((i' : ℕ) + 1)}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hn : X.IsNested i i' j₁ ε (p.strata i.succ β)
      (p.walls i (j₁.castLE (Nat.succ_le_succ i'.isLt.le)) β) (p.walls i i'.succ β)
      (p.walls (i'.castLE i.isLt.le) j₁ β)) (hε : 0 < ε q.2)
    {e pt V : ℕ → ℝ} {U : Canon.Bordism.Ambient n} (hw : ((e, U), (pt, V)) ∈ r.walls (j₁ : ℕ))
    (he : e (radialCoord i i') = 0) :
    pt (radialCoord k i') = 0 ∧ ∀ a b : ℝ, 0 ≤ a → a < ε q.2 →
      ((Pi.single (radialCoord i i') a + e, (Pi.single (radialCoord i i') b, 0) + U),
        (Pi.single (radialCoord k i') a + pt, Pi.single (radialCoord k i') b + V)) ∈
          r.walls (j₁ : ℕ) := by
  have hin : (i : ℕ) < n := i.isLt.trans_le hk
  obtain ⟨jj, hjj, hlow, hW⟩ := h.mem_walls_iff.1 hw
  obtain rfl : jj = j₁.castLE (Nat.succ_le_succ i'.isLt.le) := Fin.ext hjj
  let α := labelOf X r
  -- the vector of the link lies in the collar of the link
  obtain ⟨R, hR, hU⟩ :=
    (h.exists_mem_walls_iff hk hf (j₁.castLE (Nat.succ_le_succ i'.isLt.le)) e U).1
      ⟨(pt, V), hw⟩
  obtain ⟨-, val, hval⟩ := exists_link_of_mem_span hin hR hU
  have hsymm : ∀ v : Fin (n - (i.succ : ℕ)) → ℝ,
      ∑ d, v d • α.basis d = α.basis.repr.symm (WithLp.toLp 2 v) :=
    fun v ↦ α.basis.sum_repr_symm (WithLp.toLp 2 v)
  let z : (X.truncate i i.isLt.le).Graph (j₁.castLE (Nat.succ_le_succ i'.isLt.le)) 0 :=
    (((e, (sliceTime n i, ExtSimplex.vertex 0)), U), val)
  have hz : z ∈ X.frameCylinder i α (j₁.castLE (Nat.succ_le_succ i'.isLt.le)) := by
    refine ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, U.2 ⟨i, hin⟩,
      WithLp.toLp 2 (highPart ((i : ℕ) + 1) U.2), eq_linkDirection hin hlow, ?_⟩
    show (((e, U.1), (U.2 ⟨i, hin⟩, _)), val) ∈ X.link i _
    rw [← hsymm]
    exact hval
  obtain ⟨εL, -, hεL, hcolL⟩ := hf.2.2.2.1 i' j₁ 0
  obtain ⟨zS', hS', zE', hE', p', hp', a', b', ha', hb', hx₁, hx₂, -⟩ := (hcolL z (by
    show e (radialCoord i i') < _
    rw [he]
    exact hεL _ (Collar.sliceTime_mem_box i _))).1 hz
  obtain ⟨ιL, hιL, -, -, hprojL, -⟩ := hf.2.2.1 i' j₁ 0
  have hradL : p'.1 (radialCoord i i') = 0 := by
    have hp'' := hp'
    rw [hιL] at hp''
    obtain ⟨s, hs, hse⟩ := hp''
    have hsp : ιL s = p' := congrArg Prod.snd hse
    rw [← hsp]
    exact (hprojL s hs).2.2.1
  have hxe : e = Pi.single (radialCoord i i') a' + p'.1 := (congrArg (fun y ↦ y.1) hx₁ :)
  obtain rfl : a' = 0 := by
    have := congrFun hxe (radialCoord i i')
    rw [he, Pi.add_apply, hradL, Pi.single_eq_same, add_zero] at this
    exact this.symm
  have hxu : U.1 = Pi.single (radialCoord i i') b' + p'.2 := (congrArg Prod.fst hx₂ :)
  obtain ⟨-, -, bS, vS, hdirS, hlinkS⟩ := id hS'
  have hU₂ : U.2 = linkDirection n i bS vS := (congrArg Prod.snd hx₂ :).trans hdirS
  -- the point of the stratum and the point of the wall above the point of the link
  let hh := frameComb (i.succ : ℕ) r.vec (highPart (i.succ : ℕ) U.2)
  let zS : X.Graph i.succ l := ((q, hh), ⟨α.proj, α.basis.repr.symm vS⟩)
  have hS : zS ∈ p.strata i.succ β := (h.mem_strata_iff _ _).2 ⟨_, rfl, by
    refine congrArg (TotalSpace.mk α.proj) ?_
    rw [← α.basis.sum_repr_symm vS, hU₂]
    exact Finset.sum_congr rfl fun d _ ↦
      congrArg (· • _) (congrFun (highPart_linkDirection bS vS) d).symm⟩
  obtain ⟨ιy, hιy, -, -, hprojy, -⟩ := p.2.2.2.1 i i'.succ β
  let eS : (PointVector × (ℝ × (X.bundle i.succ).Total)) ×
      (X.bundle (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))).Total :=
    (((zS'.1.1.1, zS'.1.2.1), (bS, zS.2)), zS'.2)
  have hdom : (zS.1, eS.1.1) ∈ X.wallDomain i i'.succ (p.strata i.succ β) :=
    ⟨zS, hS, eS, hlinkS, rfl, rfl⟩
  let y := ιy (zS.1, eS.1.1)
  have hy : ((zS.1, eS.1.1), y) ∈ p.walls i i'.succ β := by
    show _ ∈ p.1.2.2 i i'.succ β
    rw [hιy]
    exact ⟨_, hdom, rfl⟩
  obtain ⟨εy, -, hεy, hcoly⟩ := p.2.2.2.2.1 i i'.succ β
  let zy : X.Graph (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) l :=
    (((Pi.single (radialCoord k i) 0 + y.1, q.2),
      (Pi.single (radialCoord k i) bS + y.2, hh.2)), zS'.2)
  have hzy : zy ∈ p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β := by
    refine (hcoly zy ?_).2 ⟨zS, hS, eS, hlinkS, y, hy, 0, bS, le_rfl, rfl, rfl, rfl, rfl⟩
    show (Pi.single (radialCoord k i) (0 : ℝ) : ℕ → ℝ) (radialCoord k i) +
      y.1 (radialCoord k i) < εy q.2
    rw [Pi.single_eq_same, (hprojy _ hdom).2.2.1, add_zero]
    exact hεy _ h.mem_box
  obtain ⟨ιp, hιp, -, -, hprojp, -⟩ := p.2.2.2.1 (i'.castLE i.isLt.le) j₁ β
  have hdomp : (zy.1, zE'.1.1) ∈
      X.wallDomain (i'.castLE i.isLt.le) j₁ (p.strata (i'.castLE i.isLt.le).succ β) :=
    ⟨zy, hzy, zE', hE', congrArg (fun y ↦ y.2.proj) hb', rfl⟩
  let w := ιp (zy.1, zE'.1.1)
  have hwp : ((zy.1, zE'.1.1), w) ∈ p.walls (i'.castLE i.isLt.le) j₁ β := by
    show _ ∈ p.1.2.2 (i'.castLE i.isLt.le) j₁ β
    rw [hιp]
    exact ⟨_, hdomp, rfl⟩
  have hN := fun A B (hA : 0 ≤ A) (hA' : A < ε q.2) ↦ hn zS hS eS hlinkS y zE'.1.1 w p' 0 A
    bS B le_rfl hε hA hA' rfl hy hwp hp'.2.2
  have h₀ := hN 0 b' le_rfl hε
  rw [← hxe, ← hxu] at h₀
  have heq := eq_of_mem_walls p hW h₀
  simp only [Prod.ext_iff, Pi.single_zero, zero_add, sub_zero] at heq
  refine ⟨?_, fun a b ha hlt ↦ ?_⟩
  · have hw0 : w.1 (radialCoord k i') = 0 := (hprojp _ hdomp).2.2.1
    have hx0 : q.1 (radialCoord k i') = 0 := (h.support (by
      have h1 : (i' : ℕ) < i := i'.isLt
      have h2 : (i : ℕ) < k := i.isLt
      simp only [radialCoord, stratumCoords, mem_ofPred_eq, Fin.val_succ]
      omega)).1
    have h1 := congrFun heq.1 (radialCoord k i')
    simp only [Pi.add_apply, hx0, zero_add, hw0] at h1
    exact h1
  refine h.mem_walls_iff.2 ⟨j₁.castLE (Nat.succ_le_succ i'.isLt.le), rfl,
    fun d hd ↦ by simp [hlow d hd], ?_⟩
  have h₁ := hN a (b' + b) ha hlt
  simp only [Prod.fst_add, Prod.snd_add, zero_add]
  have e₁ : (Pi.single (radialCoord i i') a : ℕ → ℝ) + p'.1 =
      Pi.single (radialCoord i i') a + e := by rw [hxe, Pi.single_zero, zero_add]
  have e₂ : (Pi.single (radialCoord i i') (b' + b) : ℕ → ℝ) + p'.2 =
      Pi.single (radialCoord i i') b + U.1 := by rw [hxu, Pi.single_add]; abel
  rw [e₁, e₂, Pi.single_zero, sub_zero, Pi.single_add] at h₁
  rw [add_left_comm q.1, heq.1, add_left_comm hh.1, heq.2,
    show (Pi.single (radialCoord k i') b : ℕ → ℝ) +
        (Pi.single (radialCoord k i') b' + w.2 - Pi.single (radialCoord k i) bS) =
      Pi.single (radialCoord k i') b' + Pi.single (radialCoord k i') b + w.2 -
        Pi.single (radialCoord k i) bS by abel]
  exact h₁

omit r jj

/-- **Near the corners of the links the walls move with the radial coordinate.** -/
theorem exists_isTranslated (hk : k ≤ n) (hf : ∀ α, X.IsLinkFibre i α) (p : X.Tuple m K l)
    (β : Fin m) (i' : Fin (i : ℕ)) {q₀ : (Fin n → ℝ) × ExtSimplex l}
    (hq₀ : q₀ ∈ boxFamily p.intervals) :
    ∃ c > 0, ∀ᶠ t in 𝓝 q₀, ∀ (x : TotalInf n l) (r : StratumRep (ofShape X) i.succ),
      x.2 = t → IsRepAt p β i.succ x r → IsTranslated i i' c r := by
  choose ε hεc hεpos hε using fun j ↦ p.2.2.2.2.2.1 i i' j β
  let f : (Fin n → ℝ) × ExtSimplex l → ℝ := fun t ↦
    Finset.univ.inf' Finset.univ_nonempty fun j ↦ ε j t
  have hfc : ContinuousOn f (boxFamily p.intervals) :=
    ContinuousOn.finset_inf'_apply _ fun j _ ↦ hεc j
  have hf₀ : 0 < f q₀ := (Finset.lt_inf'_iff _).2 fun j _ ↦ hεpos j _ hq₀
  obtain ⟨O, hO, hq₀O, hOf⟩ := mem_nhdsWithin.1
    ((hfc q₀ hq₀).eventually (lt_mem_nhds (half_lt_self hf₀)))
  refine ⟨f q₀ / 2, half_pos hf₀, ?_⟩
  filter_upwards [hO.mem_nhds hq₀O] with t htO x r hxt h j hj e U pt V hw he a b ha hac
  subst hxt
  let j₁ : Fin ((i' : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hlt : a < ε j₁ x.2 := hac.trans ((show f q₀ / 2 < f x.2 from hOf ⟨htO, h.mem_box⟩).trans_le
    (Finset.inf'_le _ (Finset.mem_univ j₁)))
  exact (h.walls_at_corner hk (hf _) (j₁ := j₁) (hε j₁) (hεpos j₁ _ h.mem_box) hw he).2 a b ha hlt

end CobordismSingularities.Structured.Excision
