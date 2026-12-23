import Canon.CobordismSingularities.Proofs.Excision.Comparison.BandZone
import Canon.CobordismSingularities.Proofs.Excision.Comparison.BaseZones
import Canon.CobordismSingularities.Proofs.Excision.Comparison.NoLabels
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedBand
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedInputs
import Canon.CobordismSingularities.Proofs.Excision.Product.ProductSmoothing

/-!
# Families of configurations can be smoothed

A roomy family of configurations with smooth end points, smooth on some faces, deforms to one
whose members come from a tuple of disjoint bordisms, keeping it over these faces and adding no
label: the members in coordinates are smoothed keeping the zones of the stand-ins, of the strata
and of the bands, and the sign changes of the radial coordinates, so finely that the feet are in
the parts of the points and near them against the widths of the bands.

## Main results

* `CobordismSingularities.Excision.hasConfigSmoothing`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open Product (colourIncl colourProj footPoint)

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {N : ℕ}
  {v : ExtSimplex l → ConfigMember X m K} {G : ParamFamily n n m K (ExtSimplex l)}

/-- The times and the parameter of a point in coordinates. -/
def coordBase (q : Coords n N × (Fin l → ℝ)) : (Fin n → ℝ) × (Fin l → ℝ) :=
  (q.1.2, q.2)

/-- They vary continuously. -/
theorem continuous_coordBase : Continuous (coordBase (n := n) (N := N) (l := l)) :=
  continuous_fst.snd.prodMk continuous_snd

variable (G) in
/-- The pairs of a point of the box and a point over a nearby time with both in the neighbourhood
of one part, nearer than the widths of the bands, which differ by less than a factor two. -/
def nearPairs (c : Fin k → (Fin n → ℝ) × (Fin l → ℝ) → ℝ)
    (U : Fin m → Set (Coords n N × (Fin l → ℝ))) :
    Set ((Coords n N × (Fin l → ℝ)) × Coords n N) :=
  {x | coordBase x.1 ∈ chartBox G.grid ∧ coordBase (x.2, x.1.2) ∈ chartBox G.grid ∧
    (∃ β, x.1 ∈ U β ∧ (x.2, x.1.2) ∈ U β) ∧
    ∀ i, dist x.2 x.1.1 < c i (coordBase x.1) / 16 ∧
      c i (coordBase (x.2, x.1.2)) < 2 * c i (coordBase x.1) ∧
      c i (coordBase x.1) < 2 * c i (coordBase (x.2, x.1.2))}

/-- These pairs form an open set. -/
theorem isOpen_nearPairs {c : Fin k → (Fin n → ℝ) × (Fin l → ℝ) → ℝ}
    (hc : ∀ i, ContinuousOn (c i) (chartBox G.grid))
    {U : Fin m → Set (Coords n N × (Fin l → ℝ))} (hU : ∀ β, IsOpen (U β)) :
    IsOpen (nearPairs G c U) := by
  let a : (Coords n N × (Fin l → ℝ)) × Coords n N → (Fin n → ℝ) × (Fin l → ℝ) :=
    fun x ↦ coordBase x.1
  let b : (Coords n N × (Fin l → ℝ)) × Coords n N → (Fin n → ℝ) × (Fin l → ℝ) :=
    fun x ↦ coordBase (x.2, x.1.2)
  have ha : Continuous a := continuous_coordBase.comp continuous_fst
  have hp : Continuous fun x : (Coords n N × (Fin l → ℝ)) × Coords n N ↦ (x.2, x.1.2) :=
    continuous_snd.prodMk continuous_fst.snd
  have hb : Continuous b := continuous_coordBase.comp hp
  let W := a ⁻¹' chartBox G.grid ∩ b ⁻¹' chartBox G.grid
  have hW : IsOpen W :=
    ((isOpen_chartBox G.grid).preimage ha).inter ((isOpen_chartBox G.grid).preimage hb)
  have hca : ∀ i, ContinuousOn (fun x ↦ c i (a x)) W := fun i ↦
    (hc i).comp ha.continuousOn fun x hx ↦ hx.1
  have hcb : ∀ i, ContinuousOn (fun x ↦ c i (b x)) W := fun i ↦
    (hc i).comp hb.continuousOn fun x hx ↦ hx.2
  have hlt : ∀ (f f' : (Coords n N × (Fin l → ℝ)) × Coords n N → ℝ), ContinuousOn f W →
      ContinuousOn f' W → IsOpen (W ∩ {x | f x < f' x}) := fun f f' hf hf' ↦
    (hf.prodMk hf').isOpen_inter_preimage hW (isOpen_lt continuous_fst continuous_snd)
  have heq : nearPairs G c U = (W ∩ ⋃ β, Prod.fst ⁻¹' U β ∩ (fun x ↦ (x.2, x.1.2)) ⁻¹' U β) ∩
      ⋂ i, (W ∩ {x | dist x.2 x.1.1 < c i (a x) / 16}) ∩
        ((W ∩ {x | c i (b x) < 2 * c i (a x)}) ∩ (W ∩ {x | c i (a x) < 2 * c i (b x)})) := by
    ext x
    simp only [nearPairs, W, a, b, mem_inter_iff, mem_iUnion, mem_iInter, mem_preimage,
      mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, fun i ↦ ⟨⟨⟨h₁, h₂⟩, (h₄ i).1⟩, ⟨⟨h₁, h₂⟩, (h₄ i).2.1⟩,
        ⟨h₁, h₂⟩, (h₄ i).2.2⟩⟩
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      exact ⟨h₁, h₂, h₃, fun i ↦ ⟨(h₄ i).1.2, (h₄ i).2.1.2, (h₄ i).2.2.2⟩⟩
  rw [heq]
  refine (hW.inter (isOpen_iUnion fun β ↦ ((hU β).preimage continuous_fst).inter
    ((hU β).preimage hp))).inter (isOpen_iInter_of_finite fun i ↦ (hlt _ _ ?_ ?_).inter
      ((hlt _ _ (hcb i) (continuousOn_const.mul (hca i))).inter
        (hlt _ _ (hca i) (continuousOn_const.mul (hcb i)))))
  · exact (continuous_snd.dist continuous_fst.fst).continuousOn
  · exact (hca i).div_const 16

/-- The tuple is in them with each of its points. -/
theorem mem_nearPairs_self {c : Fin k → (Fin n → ℝ) × (Fin l → ℝ) → ℝ}
    (hpos : ∀ i, ∀ x ∈ chartBox G.grid, 0 < c i x)
    {U : Fin m → Set (Coords n N × (Fin l → ℝ))} {p : Coords n N × (Fin l → ℝ)}
    (hp : coordBase p ∈ chartBox G.grid) (hU : ∃ β, p ∈ U β) : (p, p.1) ∈ nearPairs G c U := by
  refine ⟨hp, hp, hU.imp fun β h ↦ ⟨h, h⟩, fun i ↦ ?_⟩
  have := hpos i _ hp
  rw [dist_self]
  exact ⟨by positivity, by linarith, by linarith⟩

/-- Distances bound those of coordinates. -/
theorem abs_sub_inclLinear_le (w w' : Coords n N) (p : ℕ) :
    |(inclLinear n N w).1 p - (inclLinear n N w').1 p| ≤ dist w w' := by
  by_cases hp : p < N
  · have h : dist (w.1 ⟨p, hp⟩) (w'.1 ⟨p, hp⟩) ≤ dist w w' :=
      (dist_le_pi_dist w.1 w'.1 ⟨p, hp⟩).trans (le_max_left _ (dist w.2 w'.2))
    simpa [inclLinear, hp, Real.dist_eq] using h
  · simp [inclLinear, hp]

/-- Deep in a band the function of the band is small. -/
theorem bandFun_lt_of_tag (hv : IsConfigFamily v) {S : Set (Coords n N × (Fin l → ℝ))}
    (hS : IsMemberSet S v) (i : Fin k) {c : (Fin n → ℝ) × (Fin l → ℝ) → ℝ}
    {p : Coords n N × (Fin l → ℝ)} (hp : p ∈ S) (hc : 0 < c (coordBase p))
    (htag : coordTag p ≤ (i : ℕ) + 1)
    (hlt : |coordPart n (inclLinear n N p.1).1 (radialCoord k i)| < c (coordBase p) / 4) :
    bandFun k i c p < 1 / 4 := by
  obtain ⟨β, u, hu, huv, hut⟩ := exists_member_value hv hS hp
  rw [hut] at htag
  rcases (show codim u ≤ (i : ℕ) + 1 by exact_mod_cast htag).lt_or_eq with h | h
  · exact bandFun_lt_of_radial (hv.member _) hu huv (Nat.lt_succ_iff.1 h) hc hlt
  · exact bandFun_lt_of_codim (hv.member _) hu huv h

/-- **A smoothing keeping the conditions.** A roomy family of configurations with a label, smooth on
some faces, has a smoothing in coordinates which keeps its conditions and fixes these faces. -/
theorem nonempty_smoothedConfig (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x) (hv : IsConfigFamily v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) {F : Finset (Fin (l + 1))}
    (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) (d₀ : ConfigValue X) :
    Nonempty (SmoothedConfig v F) := by
  obtain ⟨G, hG⟩ := hv.fieldFamily.isMemberFamily
  obtain ⟨N₀, hN₀⟩ := G.exists_forall_isParamFamilyIn
  obtain ⟨r, hfaces⟩ := exists_isSmoothFamilyOn_faces (G := G) (hG ▸ hF)
  let N := max (max N₀ r) (n + 2)
  have hN : n + 2 ≤ N := le_max_right _ _
  have hGN : ∀ β, IsParamFamilyIn n N G.grid (G.part β) := fun β ↦
    (hN₀ β).mono ((le_max_left _ _).trans (le_max_left _ _))
  have hsm := hfaces N ((le_max_right _ _).trans (le_max_left _ _))
  have hr' : IsRoomyFamily fun s ↦ G.member s := by rwa [hG]
  obtain ⟨U, C, δ, R, hU, hUd, hpU, hδ, hR, hSR, hRspec⟩ := exists_cutInputs hGN hr'
  have hSU : ∀ β (q : Coords n N × (Fin l → ℝ)),
      inclLinear n N q.1 ∈ (v ((ExtSimplex.chart l).symm q.2)).base.part β → q ∈ U β :=
    fun β q hq ↦ hpU β q ((mem_part_coords_iff hG).2 hq)
  obtain ⟨O, Q, hO, hQ, hidem, hfixP⟩ :=
    exists_idempotentRetraction (Coords n N →L[ℝ] Coords n N)
  obtain ⟨g, W, hdef, -, hgH⟩ := exists_memberDefect hGN hsm
    Product.dotForm_self_pos hO hQ hidem hfixP
  obtain ⟨hSfib, hSbox, -, -⟩ := chartTotal_facts hGN
  set S : Set (Coords n N × (Fin l → ℝ)) :=
    (fun x ↦ paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total with hSdef
  have hmem : IsMemberSet S v := isMemberSet_preimage hG hSdef
  -- the zones and symmetries
  let sets : Unit ⊕ Fin (k + 1) ⊕ Fin k → Set ℕ := Sum.elim (fun _ ↦ univ)
    (Sum.elim (fun a ↦ stratumCoords k a) fun i ↦ stratumCoords k ((i : ℕ) + 1))
  let Λ' : Unit ⊕ Fin (k + 1) ⊕ Fin k → Type :=
    Sum.elim (fun _ ↦ ℝ) (Sum.elim (fun _ ↦ ℝ)
      fun _ ↦ Set (Fin m × WithDiscreteTopology (Σ j, X.Label j)))
  choose c hcc hc using fun i : Fin k ↦ exists_bandWidth hv hG i
  let φ' : Unit ⊕ Fin (k + 1) ⊕ Fin k → Coords n N × (Fin l → ℝ) → ℝ :=
    Sum.elim (fun _ _ ↦ 0) (Sum.elim (fun a ↦ tagDist (a : ℕ)) fun i ↦ bandFun k i (c i))
  let lam' : ∀ a, Coords n N × (Fin l → ℝ) → Λ' a
    | Sum.inl _ => coordTag
    | Sum.inr (Sum.inl _) => coordTag
    | Sum.inr (Sum.inr i) => bandLabel v i
  let box : Set (Coords n N × (Fin l → ℝ)) := {q | (q.1.2, q.2) ∈ chartBox G.grid}
  have hbox : IsOpen box :=
    (isOpen_chartBox G.grid).preimage (continuous_fst.snd.prodMk continuous_snd)
  have hcpos : ∀ i, ∀ x ∈ chartBox G.grid, 0 < c i x := fun i x hx ↦ (hc i x hx).1
  have hbase : ∀ p ∈ S, coordBase p ∈ chartBox G.grid := fun p hp ↦ hSbox hp
  have hnearS : ∀ p ∈ S, (p, p.1) ∈ nearPairs G c U := fun p hp ↦
    mem_nearPairs_self hcpos (hbase p hp) (((hmem p).1 hp).imp fun β h ↦ hSU β p h)
  obtain ⟨Z, P, hsmooth, hN', hprod, hequiv⟩ := Product.exists_productSmoothing
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)) (isOpen_chartBox G.grid) hSfib hSbox
    (fun K hKB hK ↦ isCompact_chartTotal_inter hGN hKB hK) Product.dotForm_self_pos hdef
    (isClosed_faceUnion F) hgH (κ := Unit ⊕ Fin (k + 1) ⊕ Fin k)
    (F := fun a b ↦ Product.ColourPiece (coordColour n N (sets a)) (fun _ : Fin n ↦ true) b)
    (Λ := Λ') (i := fun a ↦ colourIncl (coordColour n N (sets a)) fun _ ↦ true)
    (π := fun a ↦ colourProj (coordColour n N (sets a)) fun _ ↦ true) (φ := φ') (lam := lam')
    (by
      rintro (_ | a | i)
      exacts [isProductZone_head hv hmem hbox hk, isProductZone_support hv hmem hbox hk a,
        isProductZone_band hk hv hG hGN (hcc i) (hc i)])
    (ι := {p : Fin N // n + 2 ≤ (p : ℕ) ∧ (p : ℕ) < n + 2 + k}) (L := fun p ↦ coordFlip n N p.1)
    (fun p ↦ isSymmetry_coordFlip hv hmem hk p.2.1 p.2.2) (isOpen_nearPairs hcc hU) hnearS hR hSR
  have hfoot : ∀ z ∈ Z, footPoint g z ∈ S := fun z hz ↦ hdef.foot_mem _ (hN'.mem z hz)
  have hhd : IsHeadZoneProduct S g Z P := hprod (Sum.inl ())
  have hsp : IsSupportZoneProduct k S g Z P :=
    isSupportZoneProduct_of_tagDist fun a ↦ hprod (Sum.inr (Sum.inl a))
  have hsign : IsSignEquivariant k g Z P := isSignEquivariant_of_coordFlip hequiv
  have hnear : ∀ z ∈ Z, ∃ β, footPoint g z ∈ U β ∧ (z.1, z.2.1) ∈ U β := fun z hz ↦
    (hN'.near z hz).2.2.1
  have hradial : ∀ z ∈ Z, ∀ i : Fin k,
      |coordPart n (inclLinear n N z.1).1 (radialCoord k i) -
        coordPart n (inclLinear n N (footPoint g z).1).1 (radialCoord k i)| <
      c i (coordBase (footPoint g z)) / 16 := fun z hz i ↦
    (abs_sub_inclLinear_le _ _ _).trans_lt ((hN'.near z hz).2.2.2 i).1
  have htag : ∀ z ∈ Z, coordTag (footPoint g z) = codim (footValue g v d₀ (z.1, z.2.1)) :=
    fun z hz ↦ by
      obtain ⟨β, hβ, hval⟩ := exists_foot_mem hv hmem hfoot (d₀ := d₀) hz
      exact ((hv.member _).standIn β _ hβ _ hval).tag
  -- signs
  have hpos : ∀ z ∈ Z, IsStandard N (footValue g v d₀ (z.1, z.2.1)) z.1 →
      ∀ q < k - codim (footValue g v d₀ (z.1, z.2.1)),
        0 ≤ coordPart n (inclLinear n N (footPoint g z).1).1 q := by
    intro z hz hstd q hq
    let i : Fin k := ⟨k - 1 - q, by omega⟩
    have hqi : radialCoord k i = q := by simp only [i, radialCoord]; omega
    have hnn : 0 ≤ coordPart n (inclLinear n N z.1).1 (radialCoord k i) := by
      rw [hqi]; exact hstd.2 q hq
    rw [← hqi]
    refine coordPart_foot_nonneg i (hprod (Sum.inr (Sum.inr i))) hz ?_ hnn
    have hc0 := hcpos i _ (hbase _ (hfoot z hz))
    by_cases hlt : |coordPart n (inclLinear n N (footPoint g z).1).1 (radialCoord k i)| <
        c i (coordBase (footPoint g z)) / 8
    · refine Or.inl (bandFun_lt_of_tag hv hmem i (hfoot z hz) (hcpos i _ (hbase _ (hfoot z hz))) ?_
        (by linarith))
      rw [htag z hz]
      have : codim (footValue g v d₀ (z.1, z.2.1)) ≤ (i : ℕ) + 1 := by
        simp only [i]; omega
      exact_mod_cast this
    · exact Or.inr (by linarith [hradial z hz i, not_lt.1 hlt])
  -- deep bands
  have hdeep : ∀ (i : Fin k), ∀ q ∈ chartBox G.grid, ∃ a > 0, ∀ᶠ q' in 𝓝 q, ∀ z ∈ Z,
      z.1.2 = q'.1 → z.2.1 = q'.2 →
      (∀ b, IsCollarAt (v ((ExtSimplex.chart l).symm q'.2)) b i (footPoint g z).1.2 a) ∧
      (codim (footValue g v d₀ (z.1, z.2.1)) ≤ i →
        |coordPart n (inclLinear n N z.1).1 (radialCoord k i)| < a →
        bandFun k i (c i) (footPoint g z) < 1 / 4) ∧
      ∀ p ∈ S, p.2 = q'.2 → p.1.2 = (footPoint g z).1.2 → coordTag p ≤ i →
        |coordPart n (inclLinear n N p.1).1 (radialCoord k i)| < a →
        bandFun k i (c i) p < 1 / 4 := by
    intro i q hq
    have hc0 := hcpos i q hq
    refine ⟨c i q / 32, by positivity, ?_⟩
    filter_upwards [((hcc i).continuousAt ((isOpen_chartBox G.grid).mem_nhds hq)).eventually
      (lt_mem_nhds (half_lt_self hc0))] with q' hq' z hz ht hs
    have hb : coordBase (z.1, z.2.1) = q' := Prod.ext ht hs
    obtain ⟨hfbox, -, -, hall⟩ := hN'.near z hz
    have hall' := (hall i).2.1
    rw [show coordBase ((footPoint g z, z.1).2, (footPoint g z, z.1).1.2) = q' from hb] at hall'
    dsimp only at hfbox hall'
    have hf := hfoot z hz
    refine ⟨fun b ↦ ?_,
      fun hcd hlt ↦ bandFun_lt_of_tag hv hmem i hf (hcpos i _ (hbase _ hf)) ?_ ?_,
      fun p hp hp2 hp1 hpt hlt ↦
        bandFun_lt_of_tag hv hmem i hp (hcpos i _ (hbase p hp)) (hpt.trans (by norm_num)) ?_⟩
    · have := (hc i _ hfbox).2 b
      rw [show (coordBase (footPoint g z)).2 = q'.2 from hs] at this
      exact this.mono (by linarith)
    · rw [htag z hz]
      exact_mod_cast hcd.trans (Nat.le_succ _)
    · have := hradial z hz i
      have h2 := abs_sub_abs_le_abs_sub
        (coordPart n (inclLinear n N (footPoint g z).1).1 (radialCoord k i))
        (coordPart n (inclLinear n N z.1).1 (radialCoord k i))
      rw [abs_sub_comm] at h2
      linarith
    · rw [show coordBase p = coordBase (footPoint g z) from
        Prod.ext hp1 (hp2.trans hs.symm)]
      linarith
  have hphi0 : ∀ (i : Fin k), ∀ p ∈ S, coordTag p = (i : ℕ) + 1 →
      bandFun k i (c i) p < 1 / 4 := fun i p hp ht ↦ by
    obtain ⟨β, u, hu, huv, hut⟩ := exists_member_value hv hmem hp
    exact bandFun_lt_of_codim (hv.member _) hu huv (by exact_mod_cast hut.symm.trans ht)
  refine ⟨{
    N := N
    le := hN
    G := G
    member_eq := hG
    isParamFamilyIn := hGN
    T := R
    Z := Z
    P := P
    smoothing := hsmooth
    U := U
    isOpen_U := hU
    disjoint_U := hUd
    part_subset := hpU
    exists_U := fun z hz ↦ (hnear z hz).imp fun β h ↦ h.2
    C := C
    norm_le := fun z hz ↦ (hRspec _ _ (hsmooth.mem z hz).2).1
    δ := δ
    δ_pos := hδ
    surjective_cut := fun z hz ↦ (hRspec _ _ (hsmooth.mem z hz).2).2
    lab := footValue g v d₀
    continuousOn_lab := continuousOn_footValue hv hmem hfoot
      (hdef.isSmoothAlongFibres.continuousOn.mono
        (image_subset_iff.2 fun z hz ↦ hN'.mem z hz))
    lab_eq := fun x hx ↦ ?_
    exists_value := fun z hz ↦ ?_
    standIn := fun z hz ↦ isStandIn_point hv hmem hfoot hk hhd hz
    invariant := fun β z hz hzU y hy hfold ↦
      exists_mirror_nhds hUd hSU hmem hfoot hnear hv hk hN hhd hsign β hz hzU y hy hfold
    support := fun z hz q hq ↦ support_point hv hmem hfoot hsp hz hq
    linearIndependent := fun z hz hstd ↦ linearIndependent_smoothedValue hv hG hGN hSdef hhd
      (hN'.injOn z hz) hz (hfoot z hz) hstd (hpos z hz hstd)
    band := fun β i q hq ↦ ?_ }⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hx
    have h0 : x.1 - g x = x.1 := by rw [hdef.eq_zero x hx, sub_zero]
    have h := value_foot hv (g := g) (d₀ := d₀) (x := x) (β := β)
      (by rw [h0]; exact (mem_part_coords_iff hG).1 hβ)
    rwa [h0] at h
  · obtain ⟨β, -, hval⟩ := exists_foot_mem hv hmem hfoot (d₀ := d₀) hz
    exact ⟨_, hval⟩
  · exact exists_band_footValue hv hG hGN hk hN hlink hSdef hfoot hUd hSU hnear hpos
      (hprod (Sum.inr (Sum.inr i))) (hphi0 i)
      (fun p _ p' _ _ _ _ _ _ hm hvS hm' hvS' h ↦ bandLabel_eq_bandLabel hG hm hvS hm' hvS' h)
      (hdeep i) β q hq

/-- **Families of configurations can be smoothed**, for data whose links are links. -/
theorem hasConfigSmoothing (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x) (m : ℕ) (K : Fin n → ℕ) :
    HasConfigSmoothing X m K := by
  cases isEmpty_or_nonempty (Σ j, X.Label j) with
  | inl h => exact hasConfigSmoothing_of_isEmpty m K
  | inr h =>
    intro l F v hv hr hF hI
    obtain ⟨C⟩ := nonempty_smoothedConfig hk hlink hv hr hF
      (WithTopology.toTopology ⊥ h.some, fun _ ↦ 0)
    exact C.exists_family hv hk hr hI

end CobordismSingularities.Excision
