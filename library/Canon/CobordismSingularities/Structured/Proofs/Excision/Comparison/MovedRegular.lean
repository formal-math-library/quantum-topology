import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedFrames
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedWallValues
import Canon.CobordismSingularities.Structured.Proofs.Excision.RegularComp
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlue
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies

/-!
# Walls composed with moves are regular

Over a point of a moved member the walls are those at the foot composed with the moves.  The
vectors at the foot depend continuously on it and the frame, so the offsets do; along the links,
on vectors without components in the box, they are given from those at the foot by the moves of
the shallower stratum, which over each time and parameter are a smooth map with the linear maps as
derivatives.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfigFamily.exists_vec`: vectors from frames.
* `CobordismSingularities.Structured.Excision.IsConfigMove.hasWalls`: moved members have regular
  walls.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart fold timeBox)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]
  {v : Q → ConfigMember X m K}
  [∀ j : Fin (k + 1), ContinuousSMul (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (X.Frame j)]
  [∀ j : Fin (k + 1), T2Space (X.Frame j)]

/-- **Vectors from frames.** The vectors of a representative depend continuously on the point and
the frame. -/
theorem IsConfigFamily.exists_vec (hv : IsConfigFamily v) (hX : IsLinkData X) (j : Fin (k + 1)) :
    ∃ G : (Ambient n × Q) × X.Frame j → Fin n → Ambient n,
      ContinuousOn G {z | ∃ r, (v z.1.2).value z.1.1 = some (mkValue j r) ∧ r.frame = z.2} ∧
        ∀ (e : Ambient n) (q : Q) r, (v q).value e = some (mkValue j r) →
          G ((e, q), r.frame) = r.vec := by
  classical
  obtain ⟨w, hw, hwv⟩ := hv.fieldFamily.exists_value
  set Y : Set ((Ambient n × Q) × X.Frame j) :=
    {z | ∃ r, (v z.1.2).value z.1.1 = some (mkValue j r) ∧ r.frame = z.2} with hY
  have htot : ∀ z : Y, z.1.1 ∈ totalSet fun s ↦ (v s).base := by
    rintro ⟨z, r, hr, -⟩
    by_contra hz
    exact Option.some_ne_none _ (hr.symm.trans (hv.fieldFamily.value_eq_none z.1.2 z.1.1 hz))
  have hex : ∀ z : Y, ∃ r, (v z.1.1.2).value z.1.1.1 = some (mkValue j r) ∧ r.frame = z.1.2 :=
    fun z ↦ z.2
  choose r hr hrf using hex
  have hvec : Continuous fun z : Y ↦ (r z).vec := by
    refine continuous_vec_of_mkValue (hX.eq_one_of_smul_eq j)
      ((continuous_snd.comp continuous_subtype_val).congr fun z ↦ (hrf z).symm) ?_
    refine (hw.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk htot)).congr
      fun z ↦ Option.some_injective _ ((hwv ⟨z.1.1, htot z⟩).1.symm.trans (hr z))
  refine ⟨fun z ↦ if h : z ∈ Y then (r ⟨z, h⟩).vec else 0, ?_, fun e q r₀ hr₀ ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hvec.congr fun z ↦ by simp only [domRestrict_apply, dif_pos z.2]
  · have hz : ((e, q), r₀.frame) ∈ Y := ⟨r₀, hr₀, rfl⟩
    simp only [dif_pos hz]
    obtain ⟨g, hg⟩ := mkValue_eq_iff.1 (Option.some_injective _ ((hr ⟨_, hz⟩).symm.trans hr₀))
    obtain rfl := hX.eq_one_of_smul_eq j g _ ((congrArg Rep.frame hg).trans (hrf ⟨_, hz⟩))
    rw [one_smul] at hg
    exact congrArg Rep.vec hg.symm

variable {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}

/-- The folded foot of a point of the stratum of codimension `c`. -/
def foldedFoot (k c : ℕ) (foot : Ambient n → Q → Ambient n) (a : Ambient n × Q) :
    Ambient n × Q :=
  ((fold (k - c) (coordPart n (foot a.1 a.2).1), (foot a.1 a.2).2), a.2)

namespace IsConfigMove

variable (h : IsConfigMove v b foot ψ D) (hv : IsConfigFamily v)
include h hv

omit [∀ j : Fin (k + 1), ContinuousSMul (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (X.Frame j)]
  [∀ j : Fin (k + 1), T2Space (X.Frame j)] in
/-- The foot of a point with moved walls, read. -/
theorem exists_footWalls {β : Fin m} {i : Fin k} {j : ℕ}
    {w : (((Ambient n × Q) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ))} (hw : w ∈ memberWalls (movedMember v b foot ψ D) β i j) :
    w.1.1.1.1 ∈ (b w.1.1.1.2).part β ∧ ∃ r : StratumRep X i.succ,
      (v w.1.1.1.2).value (foot w.1.1.1.1 w.1.1.1.2) = some (mkValue i.succ r) ∧
      r.frame = w.1.1.2 ∧
      ((foldedFoot k ((i : ℕ) + 1) foot w.1.1.1).1, mkValue i.succ r) ∈
        memberStrata (v w.1.1.1.2) β ∧
      ∃ pt V, (w.1.2, (pt, V)) ∈ r.walls j ∧ w.2 =
        ((ψ w.1.1.1.2 j (pt + (foldedFoot k ((i : ℕ) + 1) foot w.1.1.1).1.1,
            (foldedFoot k ((i : ℕ) + 1) foot w.1.1.1).1.2)).1 -
          (ψ w.1.1.1.2 i.succ (foldedFoot k ((i : ℕ) + 1) foot w.1.1.1).1).1,
        (D w.1.1.1.2 j (pt + (foldedFoot k ((i : ℕ) + 1) foot w.1.1.1).1.1,
            (foldedFoot k ((i : ℕ) + 1) foot w.1.1.1).1.2) (wallVector r V w.1.2.2) -
          boxComb i.succ (withRadial k i.succ fun d ↦ D w.1.1.1.2 i.succ
            (foldedFoot k ((i : ℕ) + 1) foot w.1.1.1).1 (r.vec d)) w.1.2.2.2).1) := by
  obtain ⟨⟨⟨⟨e, q⟩, f⟩, eL, U⟩, o⟩ := w
  obtain ⟨he, r', hr', hf, hmem⟩ := hw
  obtain ⟨r, hr, rfl⟩ := h.exists_moveRep hv he hr'
  obtain ⟨pt, V, hpt, ho⟩ := mem_moveRep_walls_iff.1 hmem
  exact ⟨he, r, hr, hf, h.foot_mem_memberStrata he hr, pt, V, hpt, ho⟩

omit [∀ j : Fin (k + 1), ContinuousSMul (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (X.Frame j)]
  [∀ j : Fin (k + 1), T2Space (X.Frame j)] in
/-- Near a point of a member of codimension `c` the folded feet of nearby points of the member are
in the stratum, near the time and parameter of that of the point, and the foot extends. -/
theorem exists_footExtension {β : Fin m} {c : Fin (k + 1)} {a₀ : Ambient n × Q}
    (ha₀ : a₀.1 ∈ (b a₀.2).part β) {r₀ : StratumRep X c}
    (hr₀ : (v a₀.2).value (foot a₀.1 a₀.2) = some (mkValue c r₀))
    {O : Set ((Fin n → ℝ) × Q)} (hO : IsOpen O) (ha₀O : ((foot a₀.1 a₀.2).2, a₀.2) ∈ O) :
    ∃ (U : Set (Ambient n × Q)) (π : Ambient n × Q → Ambient n × Q), IsOpen U ∧ a₀ ∈ U ∧
      ContinuousOn (fun a ↦ (foot (π a).1 (π a).2, (π a).2)) U ∧
      ContinuousOn (fun a ↦ foldedFoot k c foot (π a)) U ∧
      (∀ a ∈ U, ((foot (π a).1 (π a).2).2, (π a).2) ∈ O ∧
        foldedFoot k c foot (π a) ∈ strataSet v c) ∧
      ∀ a ∈ U, a.1 ∈ (b a.2).part β → π a = a := by
  obtain ⟨F, hF⟩ := h.family
  have hpart : ∀ x : Ambient n × Q, x ∈ F.part β ↔ x.1 ∈ (b x.2).part β := fun x ↦
    iff_of_eq (congrArg (x.1 ∈ ·) (congrFun (congrArg FamilyMember.part (congrFun hF x.2)) β))
  obtain ⟨U₁, hU₁, ha₀U₁, π, hπ, hπF, hπfix⟩ := exists_projection_part F ((hpart a₀).2 ha₀)
  have htot : ∀ a : U₁, π a.1 ∈ totalSet b := fun a ↦
    mem_iUnion.2 ⟨β, (hpart _).1 (hπF a.1 a.2)⟩
  have hπ' : Continuous fun a : U₁ ↦ π a.1 :=
    hπ.comp_continuous continuous_subtype_val fun a ↦ a.2
  have hfoot : Continuous fun a : U₁ ↦ (foot (π a.1).1 (π a.1).2, (π a.1).2) :=
    (h.continuous_foot.comp (hπ'.subtype_mk htot)).prodMk hπ'.snd
  obtain ⟨w, hw, hwv⟩ := hv.fieldFamily.exists_value
  have hvtot : ∀ a : U₁,
      (foot (π a.1).1 (π a.1).2, (π a.1).2) ∈ totalSet fun s ↦ (v s).base := fun a ↦
    mem_iUnion.2 ⟨β, h.foot_mem β _ _ ((hpart _).1 (hπF a.1 a.2))⟩
  have hu : Continuous fun a : U₁ ↦ w ⟨_, hvtot a⟩ := hw.comp (hfoot.subtype_mk hvtot)
  let G : Set U₁ := {a | codim (w ⟨_, hvtot a⟩) = c ∧
    ((foot (π a.1).1 (π a.1).2).2, (π a.1).2) ∈ O}
  have hG : IsOpen G := ((isOpen_discrete {(c : ℕ)}).preimage (continuous_codim.comp hu)).inter
    (hO.preimage (hfoot.fst.snd.prodMk hfoot.snd))
  have ha₀G : (⟨a₀, ha₀U₁⟩ : U₁) ∈ G := by
    have hfix : π a₀ = a₀ := hπfix a₀ ha₀U₁ ((hpart a₀).2 ha₀)
    refine ⟨?_, by rw [show π (⟨a₀, ha₀U₁⟩ : U₁).1 = a₀ from hfix]; exact ha₀O⟩
    have := (hwv ⟨_, hvtot ⟨a₀, ha₀U₁⟩⟩).1
    simp only [hfix] at this ⊢
    rw [← Option.some_injective _ (hr₀.symm.trans this)]
    rfl
  have hfold : Continuous fun e : Ambient n ↦ (fold (k - (c : ℕ)) (coordPart n e.1), e.2) :=
    (continuous_pi fun p ↦ by dsimp only [fold, coordPart]; split_ifs <;> fun_prop).prodMk
      continuous_snd
  refine ⟨Subtype.val '' G, π, hU₁.isOpenMap_subtype_val _ hG, ⟨_, ha₀G, rfl⟩, ?_, ?_, ?_,
    fun a ⟨a', _, ha'⟩ ha ↦ hπfix a (ha' ▸ a'.2) ((hpart a).2 ha)⟩
  · exact (continuousOn_iff_continuous_domRestrict.2 hfoot).mono fun a ⟨a', _, ha'⟩ ↦ ha' ▸ a'.2
  · exact (continuousOn_iff_continuous_domRestrict.2 (((hfold.comp hfoot.fst).prodMk hfoot.snd))
      ).mono fun a ⟨a', _, ha'⟩ ↦ ha' ▸ a'.2
  · rintro _ ⟨a, ⟨hc, haO⟩, rfl⟩
    refine ⟨haO, β, w ⟨_, hvtot a⟩, ⟨foot (π a.1).1 (π a.1).2,
      h.foot_mem β (π a.1).2 (π a.1).1 ((hpart _).1 (hπF a.1 a.2)), _,
      (hwv ⟨_, hvtot a⟩).1, Prod.ext (Prod.ext ?_ rfl) rfl⟩, hc⟩
    show fold (k - (c : ℕ)) _ = fold (k - codim _) _
    rw [hc]

/-- **Moved members have regular walls.** -/
theorem hasWalls (hk : k ≤ n) (hX : IsLinkData X) : HasWalls (movedMember v b foot ψ D) := by
  intro β i j
  classical
  obtain ⟨G, hG, hGv⟩ := hv.exists_vec hX i.succ
  let φ : Ambient n × Q → Ambient n × Q := fun a ↦ (foot a.1 a.2, a.2)
  let xf : Ambient n × Q → Ambient n × Q := foldedFoot k ((i : ℕ) + 1) foot
  let yf : Ambient n × Q → (ℕ → ℝ) → Ambient n × Q := fun a pt ↦
    ((pt + (xf a).1.1, (xf a).1.2), a.2)
  let Λ : (((Ambient n × Q) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ)) → (ℕ → ℝ) × (ℕ → ℝ) := fun z ↦
    ((ψ z.1.1.1.2 j (yf z.1.1.1 z.2.1).1).1 - (ψ z.1.1.1.2 i.succ (xf z.1.1.1).1).1,
      (D z.1.1.1.2 j (yf z.1.1.1 z.2.1).1
          (((z.2.2, 0) : Ambient n) +
            boxComb i.succ (withRadial k i.succ (G (φ z.1.1.1, z.1.1.2))) z.1.2.2.2) -
        boxComb i.succ (withRadial k i.succ fun d ↦ D z.1.1.1.2 i.succ (xf z.1.1.1).1
          (G (φ z.1.1.1, z.1.1.2) d)) z.1.2.2.2).1)
  -- the points of the walls at feet are in the strata
  have hfootS : ∀ z : (((Ambient n × Q) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ)),
      (((φ z.1.1.1, z.1.1.2), z.1.2), z.2) ∈ memberWalls v β i j → ∃ r : StratumRep X i.succ,
        (v z.1.1.1.2).value (foot z.1.1.1.1 z.1.1.1.2) = some (mkValue i.succ r) ∧
        r.frame = z.1.1.2 ∧ xf z.1.1.1 ∈ strataSet v i.succ ∧
        yf z.1.1.1 z.2.1 ∈ strataSet v j := by
    rintro ⟨⟨⟨⟨e, q⟩, f⟩, eL, U⟩, pt, V⟩ ⟨he, r, hr, hf, hmem⟩
    have hs : ((xf (e, q)).1, mkValue i.succ r) ∈ memberStrata (v q) β :=
      ⟨_, he, _, hr, rfl⟩
    have hj : j < (i : ℕ) + 1 := not_le.1 fun hle ↦ by
      rw [(hv.walls_memberStrata hk hs).1.empty j hle] at hmem
      exact hmem
    obtain ⟨-, r', -, -, -, hy⟩ := hv.exists_wallPoint hk hs (j := ⟨j, hj⟩) hmem
    exact ⟨r, hr, hf, ⟨β, _, hs, rfl⟩, β, _, hy, rfl⟩
  refine (hv.walls β i j).of_comp (φ := φ) ?_ (Λ := Λ) ?_ (fun w hw ↦ ?_) fun w₀ hw₀ ↦ ?_
  · refine ContinuousOn.mono (s := totalSet b) ?_ ?_
    · exact continuousOn_iff_continuous_domRestrict.2
        (h.continuous_foot.prodMk (continuous_snd.comp continuous_subtype_val))
    · rintro _ ⟨w, hw, rfl⟩
      exact mem_iUnion.2 ⟨β, (h.exists_footWalls hv hw).1⟩
  · set Z := {z : (((Ambient n × Q) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ)) | (∃ w ∈ memberWalls (movedMember v b foot ψ D) β i j, w.1 = z.1) ∧
      (((φ z.1.1.1, z.1.1.2), z.1.2), z.2) ∈ memberWalls v β i j}
    rw [continuousOn_iff_continuous_domRestrict]
    have hb : ∀ z : Z, z.1.1.1.1 ∈ totalSet b := by
      rintro ⟨z, ⟨w, hw, hwz⟩, -⟩
      have := (h.exists_footWalls hv hw).1
      rw [hwz] at this
      exact mem_iUnion.2 ⟨β, this⟩
    have ha : Continuous fun z : Z ↦ z.1.1.1.1 :=
      (continuous_fst.comp (continuous_fst.comp continuous_fst)).comp continuous_subtype_val
    have hft : Continuous fun z : Z ↦ foot z.1.1.1.1.1 z.1.1.1.1.2 :=
      h.continuous_foot.comp (ha.subtype_mk hb)
    have hφ : Continuous fun z : Z ↦ φ z.1.1.1.1 := hft.prodMk ha.snd
    have hfold : Continuous fun e : Ambient n ↦ (fold (k - ((i : ℕ) + 1)) (coordPart n e.1), e.2) :=
      (continuous_pi fun p ↦ by dsimp only [fold, coordPart]; split_ifs <;> fun_prop).prodMk
        continuous_snd
    have hxf : Continuous fun z : Z ↦ xf z.1.1.1.1 := (hfold.comp hft).prodMk ha.snd
    have hyf : Continuous fun z : Z ↦ yf z.1.1.1.1 z.1.2.1 :=
      (((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).add
        hxf.fst.fst).prodMk hxf.fst.snd).prodMk ha.snd
    have hxs : ∀ z : Z, xf z.1.1.1.1 ∈ strataSet v i.succ ∧
        yf z.1.1.1.1 z.1.2.1 ∈ strataSet v j ∧
        (φ z.1.1.1.1, z.1.1.1.2) ∈
          {y : (Ambient n × Q) × X.Frame i.succ | ∃ r,
            (v y.1.2).value y.1.1 = some (mkValue i.succ r) ∧ r.frame = y.2} := fun z ↦
      let ⟨r, hr, hf, h₁, h₂⟩ := hfootS z.1 z.2.2
      ⟨h₁, h₂, r, hr, hf⟩
    have hvec : Continuous fun z : Z ↦ G (φ z.1.1.1.1, z.1.1.1.2) :=
      hG.comp_continuous (hφ.prodMk (continuous_snd.comp (continuous_fst.comp
        (continuous_fst.comp continuous_subtype_val)))) fun z ↦ (hxs z).2.2
    have hcomb : ∀ {vv : Z → Fin n → Ambient n}, Continuous vv → Continuous fun z : Z ↦
        boxComb i.succ (withRadial k i.succ (vv z)) z.1.1.2.2.2 := fun {vv} hvv ↦ by
      refine continuous_finsetSum _ fun d _ ↦ ((continuous_apply d).comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp
          (continuous_fst.comp continuous_subtype_val))))).smul ?_
      unfold boxFrame withRadial
      split_ifs <;> first | exact continuous_const | exact (continuous_apply _).comp hvv
    have hψj : Continuous fun z : Z ↦ ψ z.1.1.1.1.2 j (yf z.1.1.1.1 z.1.2.1).1 :=
      (h.continuousOn_move j).comp_continuous hyf fun z ↦ (hxs z).2.1
    have hψc : Continuous fun z : Z ↦ ψ z.1.1.1.1.2 i.succ (xf z.1.1.1.1).1 :=
      (h.continuousOn_move i.succ).comp_continuous hxf fun z ↦ (hxs z).1
    have hDc : Continuous fun z : Z ↦ fun d ↦ D z.1.1.1.1.2 i.succ (xf z.1.1.1.1).1
        (G (φ z.1.1.1.1, z.1.1.1.2) d) := continuous_pi fun d ↦
      (h.continuousOn_map i.succ).comp_continuous
        (f := fun z : Z ↦ (xf z.1.1.1.1, G (φ z.1.1.1.1, z.1.1.1.2) d))
        (hxf.prodMk ((continuous_apply d).comp hvec)) fun z ↦ ⟨(hxs z).1, mem_univ _⟩
    have hV : Continuous fun z : Z ↦ (((z.1.2.2, 0) : Ambient n) +
        boxComb i.succ (withRadial k i.succ (G (φ z.1.1.1.1, z.1.1.1.2))) z.1.1.2.2.2) :=
      ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        continuous_const).add (hcomb hvec)
    have hDj : Continuous fun z : Z ↦ D z.1.1.1.1.2 j (yf z.1.1.1.1 z.1.2.1).1
        (((z.1.2.2, 0) : Ambient n) +
          boxComb i.succ (withRadial k i.succ (G (φ z.1.1.1.1, z.1.1.1.2))) z.1.1.2.2.2) :=
      (h.continuousOn_map j).comp_continuous
        (f := fun z : Z ↦ (yf z.1.1.1.1 z.1.2.1, (((z.1.2.2, 0) : Ambient n) +
          boxComb i.succ (withRadial k i.succ (G (φ z.1.1.1.1, z.1.1.1.2))) z.1.1.2.2.2)))
        (hyf.prodMk hV) fun z ↦ ⟨(hxs z).2.1, mem_univ _⟩
    exact (hψj.fst.sub hψc.fst).prodMk (hDj.sub (hcomb hDc)).fst
  · obtain ⟨he, r, hr, hf, -, pt, V, hpt, ho⟩ := h.exists_footWalls hv hw
    refine ⟨(pt, V), ⟨h.foot_mem β _ _ he, r, hr, hf, hpt⟩, ho.trans ?_⟩
    have hvec : G (φ w.1.1.1, w.1.1.2) = r.vec := by
      rw [← hf]
      exact hGv _ _ r hr
    simp only [Λ, hvec]
    rfl
  obtain ⟨he₀, r₀, hr₀, -, hs₀, -⟩ := h.exists_footWalls hv hw₀
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = w₀.1.1.1 := ⟨_, rfl⟩
  rw [← ha₀] at he₀ hr₀ hs₀ ⊢
  have hbox : (xf a₀).1.2 ∈ timeBox (v a₀.2).base := hv.mem_timeBox_of_mem_memberStrata hs₀
  obtain ⟨O, hO, hq₀O, M, M', Φ, hΦ, hrep⟩ := h.smooth j ((xf a₀).1.2, a₀.2) hbox
  obtain ⟨O', hO', hq₀O', M₁, M₁', Φ₁, -, hrep'⟩ := h.smooth i.succ ((xf a₀).1.2, a₀.2) hbox
  obtain ⟨U, π, hU, ha₀U, hφU, hxU, hUO, hπfix⟩ :=
    h.exists_footExtension hv (c := i.succ) he₀ hr₀ (hO.inter hO')
      (show ((foot a₀.1 a₀.2).2, a₀.2) ∈ O ∩ O' from ⟨hq₀O, hq₀O'⟩)
  let N : ℕ := max M' M₁'
  let s : Ambient n × Q → Fin M → ℝ := fun a t ↦ (xf (π a)).1.1 t
  let cN : Ambient n × Q → Fin N → ℝ := fun a t ↦ -((ψ (π a).2 i.succ (xf (π a)).1).1 t)
  have hxU' : ContinuousOn (fun a ↦ xf (π a)) U := hxU
  have hs : ContinuousOn s U := continuousOn_pi.2 fun t ↦
    (continuous_apply (t : ℕ)).comp_continuousOn (continuous_fst.comp_continuousOn
      (continuous_fst.comp_continuousOn hxU'))
  have hcN : ContinuousOn cN U := continuousOn_pi.2 fun t ↦
    ((continuous_apply (t : ℕ)).comp_continuousOn (continuous_fst.comp_continuousOn
      ((h.continuousOn_move i.succ).comp hxU' fun a ha ↦ (hUO a ha).2))).neg
  have hg : ContinuousOn (fun a ↦ ((xf (π a)).1.2, (π a).2)) U :=
    (continuous_snd.comp_continuousOn (continuous_fst.comp_continuousOn hxU')).prodMk
      (continuous_snd.comp_continuousOn hxU' : ContinuousOn (fun a ↦ (xf (π a)).2) U)
  have hgO : MapsTo (fun a ↦ ((xf (π a)).1.2, (π a).2)) U O := fun a ha ↦ (hUO a ha).1.1
  have hshift : IsSmoothFamily U fun a (z : Fin M → ℝ) ↦
      s a + ContinuousLinearMap.id ℝ (Fin M → ℝ) z :=
    (IsSmoothFamily.of_contDiff (f := fun z : Fin M → ℝ ↦ z) contDiff_id).const_add_comp hs _
  have hΓ := (((hΦ.comp_param hg hgO).comp hshift).const_add_comp hcN (changeDim M' N))
  refine ⟨U, fun a ↦ φ (π a), hU, ha₀ ▸ ha₀U, hφU, M, N, _, hΓ, fun w hw hwU ↦ ?_⟩
  obtain ⟨⟨⟨a, f⟩, eL, uL, aL⟩, ow⟩ := w
  obtain ⟨he, r, hr, hf, hs₁, pt', V', hpt', how⟩ := h.exists_footWalls hv hw
  dsimp only at hwU he hr hf hs₁ hpt' how
  have hπa : π a = a := hπfix a hwU he
  refine ⟨show φ (π a) = φ a by rw [hπa], fun h0 o ho ↦ ?_⟩
  obtain rfl : aL = 0 := h0
  obtain ⟨r₁, hr₁, hf₁, hxs, hys⟩ := hfootS (((a, f), eL, uL, 0), o) ho
  obtain ⟨rfl, rfl⟩ : pt' = o.1 ∧ V' = o.2 := by
    obtain ⟨-, r₂, hr₂, hf₂, hmem₂⟩ := ho
    obtain ⟨g, hg'⟩ := mkValue_eq_iff.1 (Option.some_injective _ (hr.symm.trans hr₂))
    obtain rfl := hX.eq_one_of_smul_eq _ g _ ((congrArg Rep.frame hg').trans (hf.trans hf₂.symm))
    rw [one_smul] at hg'
    subst hg'
    exact Prod.ext_iff.1 ((hv.walls_memberStrata hk hs₁).1.unique j _ hpt' _ hmem₂ rfl)
  have hgU := hUO a hwU
  rw [hπa] at hgU
  obtain ⟨hpx, hψy, hDy⟩ := hrep (yf a o.1) hys hgU.1.1
  obtain ⟨-, hψx, -⟩ := hrep' (xf a) hxs hgU.1.2
  replace hψx : (ψ a.2 i.succ (xf a).1).1 =
      extendZero M₁' (Φ₁ ((xf a).1.2, a.2) fun t ↦ (xf a).1.1 t) := hψx
  replace hψy : (ψ a.2 j (yf a o.1).1).1 =
      extendZero M' (Φ ((xf a).1.2, a.2) fun t ↦ (yf a o.1).1.1 t) := hψy
  replace hDy : ∀ u : ℕ → ℝ, (D a.2 j (yf a o.1).1 (u, 0)).1 = extendZero M'
      (fderiv ℝ (Φ ((xf a).1.2, a.2)) (fun t ↦ (yf a o.1).1.1 t) fun t ↦ u t) := hDy
  rw [how]
  simp only [hπa]
  have harg : s a + (fun t : Fin M ↦ o.1 t) = fun t : Fin M ↦ (yf a o.1).1.1 t := by
    funext t
    show (xf (π a)).1.1 t + o.1 t = o.1 t + (xf a).1.1 t
    rw [hπa, add_comm]
  have hbox0 : ∀ vv : Fin n → Ambient n, boxComb i.succ vv (0 : Fin n → ℝ) = 0 := fun vv ↦
    map_zero (boxCombₗ i.succ vv)
  refine Prod.ext ?_ ?_
  · show (ψ a.2 j (yf a o.1).1).1 - (ψ a.2 i.succ (xf a).1).1 = extendZero N
      (cN a + changeDim M' N (Φ ((xf a).1.2, a.2) (s a + fun t : Fin M ↦ o.1 t)))
    rw [harg, hψy]
    funext p
    simp only [Pi.sub_apply, extendZero, Pi.add_apply, changeDim_apply, cN, hπa]
    rw [hψx]
    simp only [extendZero]
    have hN : M' ≤ N ∧ M₁' ≤ N := ⟨le_max_left _ _, le_max_right _ _⟩
    split_ifs <;> first | omega | ring
  · show (D a.2 j (yf a o.1).1 (((o.2, 0) : Ambient n) +
        boxComb i.succ (withRadial k i.succ r.vec) 0) -
      boxComb i.succ (withRadial k i.succ fun d ↦ D a.2 i.succ (xf a).1 (r.vec d)) 0).1 = _
    rw [hbox0, hbox0, add_zero, sub_zero, hDy]
    have hd : HasFDerivAt (fun z : Fin M → ℝ ↦ cN a +
        changeDim M' N (Φ ((xf a).1.2, a.2) (s a + ContinuousLinearMap.id ℝ (Fin M → ℝ) z)))
        ((changeDim M' N).comp ((fderiv ℝ (Φ ((xf a).1.2, a.2))
          (fun t : Fin M ↦ (yf a o.1).1.1 t)).comp (ContinuousLinearMap.id ℝ (Fin M → ℝ))))
        (fun t : Fin M ↦ o.1 t) := by
      rw [← harg]
      exact ((changeDim M' N).hasFDerivAt.comp _
        (((hΦ.1 _ hgU.1.1).differentiable (by simp) _).hasFDerivAt.comp _
          ((ContinuousLinearMap.id ℝ (Fin M → ℝ)).hasFDerivAt.const_add (s a)))).const_add (cN a)
    rw [hd.fderiv]
    exact (extendZero_changeDim (le_max_left M' M₁') _).symm

end IsConfigMove

end CobordismSingularities.Structured.Excision
