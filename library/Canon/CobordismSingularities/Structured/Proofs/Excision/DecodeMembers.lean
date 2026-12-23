import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeGraph
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum

/-!
# The walls of a smooth family of structured configurations

Over the stratum `i + 1` of a part of a smooth family of configurations the representatives of the
values give what reading an identification of the wall uses: they are defined up to rotations,
vary continuously up to rotations, use finitely many coordinates of the stratum and have regular
walls; and where the links are fibres of a datum, a combination of the directions of a frame with
a vector of a link is spanned by a representative exactly when the link has the vector.

## Main results

* `CobordismSingularities.Structured.Excision.isWallData_memberRep`: members give wall data.
* `CobordismSingularities.Structured.Excision.isWallMap_memberRep`: their walls give
  identifications.
-/

open Bundle Set Filter HigherBord Canon
open Canon.Bordism (inclLinear)
open CobordismSingularities.Excision (coordPart placeCoord coordPart_placeCoord)
open CobordismSingularities.Collar (sliceTime)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- Placing a point of a double over the standard point of the sphere is continuous. -/
theorem continuous_placeTotal (j : ℕ) :
    Continuous fun s : TotalInf n l ↦
      (((placeCoord n j s.1, s.2.1), s.2.2) : Canon.Bordism.Ambient n × ExtSimplex l) := by
  refine ((continuous_pi fun p ↦ ?_).prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)
  by_cases hp : p < n + 2
  · simp only [placeCoord, if_pos hp]
    exact continuous_const
  · simp only [placeCoord, if_neg hp]
    exact (continuous_apply _).comp continuous_fst

variable {X : StructuredShape n k} {v : ExtSimplex l → ConfigMember (ofShape X) m K}
  {j : Fin (k + 1)} {β : Fin m}

/-- A representative over a point of a double gives the value there. -/
theorem memberRep_iff (hk : k ≤ n) (hv : IsConfigFamily v) {s : TotalInf n l}
    {r : StratumRep (ofShape X) j} :
    memberRep v j β s r ↔ (∀ q < k - (j : ℕ), 0 ≤ s.1 q) ∧
      (placeCoord n j s.1, s.2.1) ∈ (v s.2.2).base.part β ∧
      (v s.2.2).value (placeCoord n j s.1, s.2.1) = some (mkValue j r) :=
  (hv.member _).mem_memberStrata_iff hk

/-- The representatives at a point are those that differ by rotations. -/
theorem memberRep_iff_exists_smul (hk : k ≤ n) (hv : IsConfigFamily v) {s : TotalInf n l}
    {r : StratumRep (ofShape X) j} (hr : memberRep v j β s r) (r' : StratumRep (ofShape X) j) :
    memberRep v j β s r' ↔ ∃ g : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ, g • r = r' := by
  obtain ⟨hpos, hmem, hval⟩ := (memberRep_iff hk hv).1 hr
  rw [memberRep_iff hk hv]
  refine ⟨fun h ↦ mkValue_eq_iff.1 (Option.some_injective _ (h.2.2.symm.trans hval)),
    fun h ↦ ⟨hpos, hmem, hval.trans (congrArg some (mkValue_eq_iff.2 h).symm)⟩⟩

/-- The vectors of a representative are independent, those from `n - j` on zero. -/
theorem linearIndependent_of_memberRep (hk : k ≤ n) (hv : IsConfigFamily v) {s : TotalInf n l}
    {r : StratumRep (ofShape X) j} (hr : memberRep v j β s r) :
    LinearIndependent ℝ (fun d : Fin (n - (j : ℕ)) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, n - (j : ℕ) ≤ d → r.vec d = 0 := by
  obtain ⟨hpos, hmem, hval⟩ := (memberRep_iff hk hv).1 hr
  obtain ⟨hli, hd, -⟩ := (hv.member _).frame β _ hmem _ hval
    (by rw [coordPart_placeCoord]; exact hpos) j r rfl
  exact ⟨hli, fun d ↦ (hd d).2⟩

/-- The points and vectors of representatives are among those of the graphs. -/
theorem exists_mem_familyGraph (hk : k ≤ n) (hv : IsConfigFamily v) {s : TotalInf n l}
    {r : StratumRep (ofShape X) j} (hr : memberRep v j β s r) (d : Fin n) :
    ∃ z ∈ familyGraph v j β, z.1.1 = s ∧ z.1.2 = r.vec d := by
  by_cases hd : (d : ℕ) < n - j
  · exact ⟨((s, frameComb (j : ℕ) r.vec (Pi.single ⟨d, hd⟩ 1)), ⟨r.frame.proj, _⟩),
      ⟨r, hr, _, rfl, rfl⟩, rfl, by simp [frameComb, Pi.single_apply]⟩
  · exact ⟨((s, frameComb (j : ℕ) r.vec 0), ⟨r.frame.proj, _⟩), ⟨r, hr, _, rfl, rfl⟩, rfl,
      (map_zero _).trans ((linearIndependent_of_memberRep hk hv hr).2 d (not_lt.1 hd)).symm⟩

/-- Near a point the classes of representatives are near. -/
theorem eventually_memberRep (hk : k ≤ n) (hv : IsConfigFamily v) {s : TotalInf n l}
    {r : StratumRep (ofShape X) j} (hr : memberRep v j β s r) {M : Set (StratumRep (ofShape X) j)}
    (hM : M ∈ 𝓝 r) :
    ∀ᶠ s' in 𝓝 s, ∀ r', memberRep v j β s' r' →
      ∃ g : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ, g • r' ∈ M := by
  let S := {s' : TotalInf n l // ∃ r', memberRep v j β s' r'}
  obtain ⟨w₀, hw₀c, hw₀⟩ := hv.fieldFamily.exists_value
  have hmem : ∀ s' : S, (placeCoord n j s'.1.1, s'.1.2.1) ∈ (v s'.1.2.2).base.part β :=
    fun s' ↦ ((memberRep_iff hk hv).1 s'.2.choose_spec).2.1
  let w : S → ConfigValue (ofShape X) := fun s' ↦
    w₀ ⟨(_, s'.1.2.2), mem_iUnion.2 ⟨β, hmem s'⟩⟩
  have hwc : Continuous w := hw₀c.comp
    (((continuous_placeTotal j).comp continuous_subtype_val).subtype_mk _)
  have hw : ∀ (s' : S) r', memberRep v j β s'.1 r' → w s' = mkValue j r' := fun s' r' h ↦
    Option.some_injective _ ((hw₀ ⟨(_, s'.1.2.2), mem_iUnion.2 ⟨β, hmem s'⟩⟩).1.symm.trans
      ((memberRep_iff hk hv).1 h).2.2)
  let V : Set (ConfigValue (ofShape X)) := mkValue j '' interior M
  have hV : IsOpen V := by
    have : V = Sigma.mk j '' (Quotient.mk (MulAction.orbitRel
        (Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ) (StratumRep (ofShape X) j)) ''
          interior M) := by rw [image_image]; rfl
    rw [this]
    exact isOpenMap_sigmaMk _ (isOpenMap_quotient_mk'_mul _ isOpen_interior)
  have hs : w ⟨s, r, hr⟩ ∈ V := ⟨r, mem_interior_iff_mem_nhds.2 hM, (hw ⟨s, r, hr⟩ r hr).symm⟩
  obtain ⟨U, hU, hUS⟩ := (mem_nhds_induced Subtype.val (⟨s, r, hr⟩ : S) _).1
    (hwc.continuousAt.preimage_mem_nhds (hV.mem_nhds hs))
  refine mem_of_superset hU fun s' hs' r' hr' ↦ ?_
  obtain ⟨r'', hr'', he⟩ := hUS (a := ⟨s', r', hr'⟩) hs'
  obtain ⟨g, hg⟩ := mkValue_eq_iff.1 (he.trans (hw ⟨s', r', hr'⟩ r' hr'))
  exact ⟨g, hg ▸ interior_subset hr''⟩

/-- A vector of a link is spanned with any directions of the box from `i + 1` on by a
representative exactly when the link has it. -/
theorem exists_mem_span_iff {i : Fin k} (hX : ∀ α, X.IsLinkFibre i α) {j : Fin ((i : ℕ) + 1)}
    (f : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber) (e u : ℕ → ℝ)
    (b : Fin (n - (i.succ : ℕ)) → ℝ) :
    (∃ r', (e, r') ∈ (ofShape X).link i f j ∧
        ((u, highBox (i.succ : ℕ) b) : Canon.Bordism.Ambient n) ∈
          Submodule.span ℝ (range r'.vec)) ↔
      ∃ zE ∈ X.link i j, zE.1.2.2.proj = f.proj ∧ zE.1.1 = (e, u) := by
  constructor
  · rintro ⟨r', hr', hU⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hU
    obtain ⟨b', v', -, hlink⟩ := hr'.2.2 fun q ↦ c (q.castLE (Nat.sub_le _ _))
    have hsum : ∑ q : Fin (n - (j : ℕ)), c (q.castLE (Nat.sub_le _ _)) •
        r'.vec (q.castLE (Nat.sub_le _ _)) = ∑ d, c d • r'.vec d :=
      Fintype.sum_of_injective (Fin.castLE (Nat.sub_le n (j : ℕ))) (Fin.castLE_injective _)
        _ _ (fun d hd ↦ by
          rw [show r'.vec d = 0 from hr'.1 d (le_of_not_gt fun hlt ↦ hd ⟨⟨d, hlt⟩, rfl⟩),
            smul_zero]) fun _ ↦ rfl
    rw [hsum, hc] at hlink
    exact ⟨_, hlink, rfl, rfl⟩
  · rintro ⟨zE, hE, hp, he⟩
    obtain ⟨v', hv'⟩ := Extend.mk_repr_symm_repr (α := f) hp
    let z : (X.truncate i i.isLt.le).Graph j 0 :=
      (((e, (sliceTime n i, ExtSimplex.vertex 0)), (u, linkDirection n i zE.1.2.1 v')), zE.2)
    have hz : z ∈ X.frameCylinder i f j := by
      refine ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, _, v', rfl, ?_⟩
      show (((e, u), (zE.1.2.1, _)), zE.2) ∈ X.link i j
      rw [← hv', ← he]
      exact hE
    obtain ⟨z', hz', h₁, h₂, h₃⟩ :=
      Extend.exists_mem_frameCylinder_direction (hX f) hz 0 (WithLp.toLp 2 b)
    obtain ⟨R, hR⟩ := exists_mem_fibreLink (hX f) hz
    refine ⟨R, hR, ?_⟩
    obtain ⟨r, σ, -, hσ⟩ := (hX f).1 j
    have hz'' : (((e, (sliceTime n i, ExtSimplex.vertex 0)),
        (u, highBox (i.succ : ℕ) b)), z'.2) ∈ X.frameCylinder i f j := by
      have hh : linkDirection n i 0 (WithLp.toLp 2 b) = highBox (i.succ : ℕ) b := funext fun d ↦ by
        by_cases hd : (i : ℕ) < d
        · simp only [linkDirection, highBox, dif_pos hd,
            dif_pos (show (i.succ : ℕ) ≤ d from hd)]
          rfl
        · simp only [linkDirection, highBox, dif_neg hd,
            dif_neg (show ¬(i.succ : ℕ) ≤ d from hd), ite_self]
      have e' : (((e, (sliceTime n i, ExtSimplex.vertex 0)), (u, highBox (i.succ : ℕ) b)), z'.2) =
          z' := Prod.ext (Prod.ext h₁.symm (Prod.ext h₂.symm (hh.symm.trans h₃.symm))) rfl
      exact e' ▸ hz'
    obtain ⟨w, -, hw⟩ := ((isVecAt_of_mem_fibreLink hR).mem_iff (hσ 0).2.2 _ _).1 hz''
    rw [hw]
    exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self _))

variable {q : StablePBordTuple n n m K l}

/-- **Members give wall data.** -/
theorem isWallData_memberRep (hk : k ≤ n) {i : Fin k} (hX : ∀ α, X.IsLinkFibre i α)
    (hv : IsConfigFamily v) (hq : q.toFamily.member = fun s ↦ (v s).base)
    (j : Fin ((i : ℕ) + 1)) :
    IsWallData X i j (familyGraph v i.succ β) (memberRep v i.succ β) where
  rep_iff s r hr r' := memberRep_iff_exists_smul hk hv hr r'
  walls s r hr :=
    ((hv.member _).walls β _ ((memberRep_iff hk hv).1 hr).2.1 _ ((memberRep_iff hk hv).1 hr).2.2
      i r rfl).1
  linearIndependent s r hr := (linearIndependent_of_memberRep hk hv hr).1
  support s r hr p hp := by
    refine ⟨?_, fun d ↦ ?_⟩
    · obtain ⟨z, hz, hzs, -⟩ :=
        exists_mem_familyGraph hk hv hr ⟨0, (Nat.zero_lt_of_lt i.isLt).trans_le hk⟩
      exact hzs ▸ (familyGraph_support hk hv hq i.succ β hz hp).1
    · obtain ⟨z, hz, -, hzd⟩ := exists_mem_familyGraph hk hv hr d
      exact hzd ▸ (familyGraph_support hk hv hq i.succ β hz hp).2
  finite := by
    obtain ⟨R, τ, hτ⟩ := exists_doubles hk hv hq i.succ
    obtain ⟨F, -, -, hG⟩ := isBundleGraph_familyGraph hk hv i.succ β (τ β) (hτ β).2.1 (hτ β).2.2
    refine ⟨R, fun s r hr p hp ↦ ?_⟩
    have h0 : ∀ z ∈ familyGraph v i.succ β, z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
      rw [hG]
      rintro _ ⟨c, rfl⟩
      exact ⟨dif_neg (not_lt.2 hp), dif_neg (not_lt.2 hp)⟩
    refine ⟨?_, fun d ↦ ?_⟩
    · obtain ⟨z, hz, hzs, -⟩ :=
        exists_mem_familyGraph hk hv hr ⟨0, (Nat.zero_lt_of_lt i.isLt).trans_le hk⟩
      exact hzs ▸ (h0 z hz).1
    · obtain ⟨z, hz, -, hzd⟩ := exists_mem_familyGraph hk hv hr d
      exact hzd ▸ (h0 z hz).2
  nearby s r hr M hM := eventually_memberRep hk hv hr hM
  regular := by
    refine (hv.walls β i j).comap (continuous_placeTotal (i.succ : ℕ)) fun w ⟨r, hr, hf, hw⟩ ↦ ?_
    obtain ⟨-, hmem, hval⟩ := (memberRep_iff hk hv).1 hr
    exact ⟨hmem, r, hval, hf, hw⟩
  graph z := Iff.rfl
  domain := exists_mem_span_iff hX

/-- **The walls of members give identifications of the walls.** -/
theorem isWallMap_memberRep (hk : k ≤ n) {i : Fin k} (hX : ∀ α, X.IsLinkFibre i α)
    (hv : IsConfigFamily v) (hq : q.toFamily.member = fun s ↦ (v s).base)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    IsWallMap k i (X.wallDomain i j (familyGraph v i.succ β))
      (decodeWall X i j (memberRep v i.succ β)) :=
  (isWallData_memberRep hk hX hv hq j).isWallMap

end CobordismSingularities.Structured.Excision
