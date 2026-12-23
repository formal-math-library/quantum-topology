import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetPoints
import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily.Coords
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls

/-!
# The walls of offsets of the doubles of the links

Over the moved point of a point next to the deepest stratum the walls that offsets with lifts give
are read from this point and the vectors of its representative alone, and so they are walls into
the coordinates of the strata, equivariant in the frame, zero on the radial vector and constant
along the rays near the deepest stratum, translated near the corners of the links and nested.

## Main definitions

* `CobordismSingularities.Collar.linkLift k r`: vectors in the coordinates of the link.
* `CobordismSingularities.Collar.offsetValue ι h j x V e U b`: an offset with a vector.

## Main results

* `CobordismSingularities.Collar.IsOffsetData.mem_offsetWalls_iff`: the walls over a moved point.
* `CobordismSingularities.Collar.IsOffsetData.isWalls_offsetWalls`: they are walls.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (fold linkEmb_eq_push)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep Walls IsWalls IsTranslated
  IsLinkData rotWalls rotBox padSMul boxComb boxCombₗ boxFrame compWalls)
open CobordismSingularities.StrataSmoothing (radialIndex exists_radialCoord_eq radialCoord_lt)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- The vectors of `ℝ^r` in the coordinates of the link. -/
def linkLift (k r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun v := linkEmb (k + 1) k (extendZero r v)
  map_add' v w := by
    rw [← linkEmb_add k.le_succ]
    congr 1
    funext p
    simp only [extendZero, Pi.add_apply]
    split_ifs <;> simp
  map_smul' b v := by
    rw [RingHom.id_apply, linkEmb_eq_push, linkEmb_eq_push,
      ← push_smul (linkCoord_injective k.le_succ)]
    congr 1
    funext p
    simp only [extendZero, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

/-- The vectors in the coordinates of the link. -/
theorem linkLift_apply {k r : ℕ} (v : Fin r → ℝ) :
    linkLift k r v = linkEmb (k + 1) k (extendZero r v) :=
  rfl

/-- Nothing is lost in the coordinates of the link. -/
theorem linkLift_injective (k r : ℕ) : Function.Injective (linkLift k r) :=
  fun _ _ h ↦ extendZero_injective r (linkEmb_injective k.le_succ h)

/-- A radial direction in the coordinates of the link. -/
theorem linkLift_smul_dir {k r : ℕ} (h : k ≤ r) (i : Fin k) (b : ℝ) :
    linkLift k r (b • (linkStrataCoords h).dir i) = Pi.single (radialCoord (k + 1) i) b := by
  rw [← linkEmb_single_radialCoord i.isLt k.le_succ, linkLift_apply]
  congr 1
  funext p
  show extendZero r (b • (Pi.single (radialIndex h i) 1 : Fin r → ℝ)) p = _
  by_cases hp : p = radialCoord k i
  · subst hp
    rw [StrataSmoothing.extendZero_radialCoord h]
    simp
  · rw [Pi.single_eq_of_ne hp]
    unfold extendZero
    split_ifs with hpr
    · simp [show (⟨p, hpr⟩ : Fin r) ≠ radialIndex h i from fun e ↦ hp (congrArg Fin.val e)]
    · rfl

/-- Adding a radial direction in `ℝ^M` adds a radial entry. -/
theorem extendZero_add_smul_dir {k M : ℕ} (h : k ≤ M) (i : Fin k) (U : Fin M → ℝ) (b : ℝ) :
    extendZero M (U + b • (linkStrataCoords h).dir i) =
      Pi.single (radialCoord k i) b + extendZero M U := by
  funext p
  show extendZero M (U + b • (Pi.single (radialIndex h i) 1 : Fin M → ℝ)) p = _
  by_cases hp : p = radialCoord k i
  · subst hp
    rw [StrataSmoothing.extendZero_radialCoord h]
    simp [StrataSmoothing.extendZero_radialCoord h]
    ring
  · rw [Pi.add_apply, Pi.single_eq_of_ne hp]
    unfold extendZero
    split_ifs with hpr
    · simp [show (⟨p, hpr⟩ : Fin M) ≠ radialIndex h i from fun e ↦ hp (congrArg Fin.val e)]
    · simp

/-- A reflection changes the sign of its radial coordinate. -/
theorem radial_linkStrataCoords_flip {k N : ℕ} (h : k ≤ N) (i : Fin k) (v : Fin N → ℝ) :
    (linkStrataCoords h).radial i ((linkStrataCoords h).flip i v) =
      -(linkStrataCoords h).radial i v := by
  simp only [StrataSmoothing.StrataCoords.flip_apply, map_sub, map_smul,
    StrataSmoothing.StrataCoords.radial_dir, if_true, smul_eq_mul, mul_one]
  ring

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r}

variable (ι h) in
/-- The offset of the point `e` of a link over `x` and the image of a vector with the components
`b` along the box, combined by `V`, in the coordinates of the link. -/
def offsetValue (j : Fin (k + 1)) (x : Point n a.len) (V : Fin n → Ambient n) (e U : Fin M → ℝ)
    (b : Fin n → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (linkLift k r (ι j x e), linkLift k r (fderiv ℝ (ι j x) e U +
    h j (x, ι j x e) (projLinear n N (boxComb (k + 1) V b))))

/-- Combinations of the box vectors of a frame with the radial vector. -/
theorem boxComb_coneFrame (hk : k < n) {f : Fin n → Ambient n}
    (hf : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → f d = 0) (b : Fin n → ℝ) :
    boxComb (k + 1) (coneFrame k f) b =
      boxComb (k + 1) f b + b ⟨k, hk⟩ • ((Pi.single 0 1, 0) : Ambient n) := by
  have hframe : ∀ d : Fin n, boxFrame (k + 1) (coneFrame k f) d = boxFrame (k + 1) f d +
      if d = ⟨k, hk⟩ then ((Pi.single 0 1, 0) : Ambient n) else 0 := fun d ↦ by
    have := d.isLt
    simp only [boxFrame, Fin.ext_iff]
    split_ifs with h₁ h₂ h₂ h₃
    · omega
    · rw [add_zero, coneFrame, if_pos (show (d : ℕ) - (k + 1) < n - (k + 1) by omega)]
    · rw [hf _ le_rfl, zero_add, coneFrame, if_neg (lt_irrefl _), if_pos rfl]
    all_goals first | omega | simp
  rw [boxComb, boxComb]
  simp only [hframe, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
  simp

/-- The moved point has one source in the coordinates of the double. -/
theorem IsClassConfig.fst_eq_of_move_eq (hk : k < n) (hσ : IsClassConfig σ) {β β' : Fin m}
    {z z' : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata σ β) (hz' : z' ∈ liftStrata σ β')
    (he : (((collarMove k z.1.1.1, z.1.1.2), z.1.2) : Point n a.len) =
      ((collarMove k z'.1.1.1, z'.1.1.2), z'.1.2)) : z.1 = z'.1 := by
  simp only [Prod.ext_iff] at he
  exact Prod.ext (Prod.ext (collarMove_injOn ((hσ β).isPointSupported hk hz).1
    ((hσ β').isPointSupported hk hz').1 he.1.1) he.1.2) he.2

namespace IsOffsetData

section Point

variable (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
  (hι : IsOffsetData σ univ ι h hM hr) {β : Fin m} {x : Point n a.len}
  {v : Excision.ConfigValue (pointShape n k)} {u : X.Frame (Fin.last k).succ}
  (hS : (x, (v, u)) ∈ liftStrata σ β) (hc : Excision.codim v = k)

include hk hσ hS hc in
/-- The point is in the doubles, with one class. -/
theorem point_mem : x ∈ doubleOn σ univ ∧ foldOne x = x ∧
    pointClasses σ x = {Quotient.mk _ u} := by
  obtain ⟨hx, hfold⟩ := (hσ β).mem_doubleOn hk hS hc
  exact ⟨hx, hfold, hσ.pointClasses_eq hk (by rw [hfold]; exact hS) hc⟩

include hk hX hσ hι hS hc

/-- The points and vectors of a link over the point. -/
theorem wall_data {j : Fin (k + 1)} {e U : Fin M → ℝ} {W : Ambient n}
    {rep : StratumRep X (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))}
    (hrep : (extendZero M e, rep) ∈ X.link (Fin.last k) u j)
    (hW : W ∈ Submodule.span ℝ (range rep.vec)) (hU : W.1 = extendZero M U) :
    e ∈ pointLink σ j M x ∧
      U ∈ Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x) e) ∧
      (∀ i : Fin k, j ≤ i.castSucc → 0 ≤ (linkStrataCoords hM).radial i e) ∧
      ∀ d : Fin n, (d : ℕ) < k → W.2 d = 0 := by
  obtain ⟨hx, -, hu⟩ := point_mem hk hσ hS hc
  obtain ⟨e', he', hmem, hpos⟩ := exists_eq_extendZero_of_link hu (hι.links x hx) hX hM hrep
  obtain rfl : e = e' := extendZero_injective M he'
  obtain ⟨U', hU', hW', hbox⟩ := (mem_span_vec_iff hu (hι.links x hx) hX hrep).1 hW
  obtain rfl : U = U' := extendZero_injective M (hU.symm.trans hW')
  exact ⟨hmem, hU', hpos, hbox⟩

/-- **The walls over a moved point**, read from the point next to the deepest stratum. -/
theorem mem_offsetWalls_iff {j : ℕ} {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))} :
    w ∈ offsetWalls σ ι h ((collarMove k x.1.1, x.1.2), x.2) u j ↔
      ∃ (hj : j < k + 1) (e U : Fin M → ℝ),
        (∃ rep, (extendZero M e, rep) ∈ X.link (Fin.last k) u ⟨j, hj⟩ ∧
          w.1.2 ∈ Submodule.span ℝ (range rep.vec)) ∧
        w.1.1 = extendZero M e ∧ w.1.2.1 = extendZero M U ∧
        w.2 = offsetValue ι h ⟨j, hj⟩ x v.2 e U w.1.2.2 := by
  refine ⟨?_, fun ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he, hU, hw⟩ ↦
    ⟨hj, β, _, hS, rfl, rfl, rep, he ▸ hrep, hspan, e, U, he, hU, hw⟩⟩
  rintro ⟨hj, β', ⟨x', v', u'⟩, hS', hz, hu', rep, hrep, hspan, e, U, he, hU, hw⟩
  obtain rfl : u' = u := hu'
  rw [he] at hrep
  obtain rfl : x = x' := hσ.fst_eq_of_move_eq hk hS hS' hz
  refine ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he, hU, hw.trans ?_⟩
  obtain ⟨hmem, -⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU
  obtain ⟨hx, -, -⟩ := point_mem hk hσ hS hc
  have heq : ∀ {β₁ : Fin m} {v₁ : Excision.ConfigValue (pointShape n k)},
      (x, (v₁, u')) ∈ liftStrata σ β₁ → Excision.codim v₁ = k → v₁ = v := fun {β₁ v₁} h₁ hc₁ ↦ by
    obtain ⟨-, g, hg, hgu⟩ := hσ.exists_pointRotate_eq hk.le h₁ hS hc₁ hc
    rw [hX.eq_one_of_smul_eq (Fin.last k).succ g u' hgu] at hg
    exact (pointRotate_one v₁).symm.trans hg
  rcases codim_pointShape v' with hk' | hk'
  · rw [heq hS' hk']
    rfl
  · have hbox : timeParam x ∈ σ.family.intervals.box :=
      ((hσ β).isBordismFamilyOfDim_classDouble hk.le).mem_box x
        ((hσ β).mem_classDouble_of_mem_liftStrata hk.le hS hc).1
    obtain ⟨O, -, hO, c, hc', hcone⟩ := (hσ β').exists_coneLift hk hbox
    obtain ⟨v₁, hv₁, hck, hv₁f⟩ := hcone _ hS' hk' hO 0 le_rfl hc'
    rw [Pi.single_zero, zero_add] at hv₁
    rw [← heq hv₁ hck]
    show _ = offsetValue ι h ⟨j, hj⟩ x v₁.2 e U w.1.2.2
    have hf : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) → v'.2 d = 0 := fun d ↦
      (((hσ β').frame_mem_liftStrata (show k + 1 ≤ n by omega) hS' hk').2 d).2
    have h0 : x.1.1 0 = 0 := (hσ β').apply_zero_of_codim hk hS' hk'
    have hx₀ : (((Function.update x.1.1 0 0, x.1.2), x.2) : Point n a.len) = x :=
      Prod.ext (Prod.ext (Function.update_eq_self_iff.2 h0.symm) rfl) rfl
    obtain ⟨O', -, hO', c', hc'', hray⟩ := hι.ray _ hbox trivial
    obtain ⟨-, -, hkill⟩ := hray x hx hO' (by rw [h0, abs_zero]; exact hc'') ⟨j, hj⟩ e
      (by rw [hx₀]; exact hmem)
    have hb : h ⟨j, hj⟩ (x, ι ⟨j, hj⟩ x e)
        (projLinear n N (boxComb (k + 1) (coneFrame k v'.2) w.1.2.2)) =
        h ⟨j, hj⟩ (x, ι ⟨j, hj⟩ x e) (projLinear n N (boxComb (k + 1) v'.2 w.1.2.2)) := by
      rw [boxComb_coneFrame hk hf, map_add, map_add, map_smul, map_smul,
        hkill (projLinear n N ((Pi.single 0 1, 0) : Ambient n)) rfl
          (fun q hq ↦ Pi.single_eq_of_ne hq _), smul_zero, add_zero]
    simp only [offsetValue, hv₁f, hb]
    rfl

/-- **The walls of offsets are walls.** -/
theorem isWalls_offsetWalls {z : StratumRep X (Fin.last k).succ} (hu : z.frame = u)
    (hz : z.walls = offsetWalls σ ι h ((collarMove k x.1.1, x.1.2), x.2) u) :
    IsWalls (Fin.last k) z := by
  obtain ⟨hx, -, hcl⟩ := point_mem hk hσ hS hc
  constructor
  · intro j w hw w' hw' he
    rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc] at hw hw'
    obtain ⟨_, e, U, -, he₁, hU₁, hv⟩ := hw
    obtain ⟨_, e', U', -, he₂, hU₂, hv'⟩ := hw'
    obtain rfl : e = e' := extendZero_injective M (by rw [← he₁, ← he₂, he])
    obtain rfl : U = U' := extendZero_injective M (by rw [← hU₁, ← hU₂, he])
    rw [hv, hv', he]
  · intro j w hw w' hw' hv hb
    rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc] at hw hw'
    obtain ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he₁, hU₁, hv₁⟩ := hw
    obtain ⟨_, e', U', ⟨rep', hrep', hspan'⟩, he₂, hU₂, hv₂⟩ := hw'
    obtain ⟨he, hUt, -⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU₁
    obtain ⟨he', hUt', -⟩ := wall_data hk hX hσ hι hS hc hrep' hspan' hU₂
    rw [hv₁, hv₂, hb] at hv
    obtain rfl : e = e' := hι.injOn ⟨j, hj⟩ x hx he he'
      (linkLift_injective k r (congrArg Prod.fst hv))
    obtain rfl : U = U' := sub_eq_zero.1 <| hι.immersive ⟨j, hj⟩ x hx e he _
      (Submodule.sub_mem _ hUt hUt') <| by
        rw [map_sub, sub_eq_zero]
        exact add_right_cancel (linkLift_injective k r (congrArg Prod.snd hv))
    exact Prod.ext (he₁.trans he₂.symm) (Prod.ext (hU₁.trans hU₂.symm) hb)
  · intro j e' W
    rw [hu]
    refine ⟨fun ⟨o, ho⟩ ↦ ?_, fun ⟨rep, hrep, hW⟩ ↦ ?_⟩
    · rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc] at ho
      obtain ⟨_, e, U, ⟨rep, hrep, hspan⟩, he, -, -⟩ := ho
      exact ⟨rep, by rw [show e' = extendZero M e from he]; exact hrep, hspan⟩
    · obtain ⟨e, rfl, -, -⟩ := exists_eq_extendZero_of_link hcl (hι.links x hx) hX hM hrep
      obtain ⟨U, -, hU, -⟩ := (mem_span_vec_iff hcl (hι.links x hx) hX hrep).1 hW
      exact ⟨offsetValue ι h j x v.2 e U W.2, by
        rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc]
        exact ⟨j.isLt, e, U, ⟨rep, hrep, hW⟩, rfl, hU, rfl⟩⟩
  · intro j hj
    refine eq_empty_of_forall_notMem fun w hw ↦ ?_
    rw [hz] at hw
    obtain ⟨hj', -⟩ := hw
    simp only [Fin.val_last] at hj
    omega
  · intro j e' W W' pt V V' hw hw'
    rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc] at hw hw' ⊢
    obtain ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he₁, hU₁, hv⟩ := hw
    obtain ⟨_, e₂, U', ⟨rep', hrep', hspan'⟩, he₂, hU₂, hv'⟩ := hw'
    obtain rfl : e = e₂ := extendZero_injective M (he₁.symm.trans he₂)
    obtain ⟨-, hUt, -, hbox⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU₁
    obtain ⟨-, hUt', -, hbox'⟩ := wall_data hk hX hσ hι hS hc hrep' hspan' hU₂
    have hsum : (W + W').1 = extendZero M (U + U') := by
      funext p
      show W.1 p + W'.1 p = _
      rw [(hU₁ : W.1 = _), (hU₂ : W'.1 = _)]
      simp only [Pi.add_apply, extendZero]
      split_ifs <;> simp
    refine ⟨hj, e, U + U', ⟨rep, hrep, (mem_span_vec_iff hcl (hι.links x hx) hX hrep).2
      ⟨_, Submodule.add_mem _ hUt hUt', hsum, fun d hd ↦ by
        show W.2 d + W'.2 d = 0
        rw [(hbox d hd : W.2 d = 0), (hbox' d hd : W'.2 d = 0), add_zero]⟩⟩,
      he₁, hsum, Prod.ext (congrArg Prod.fst hv :) ?_⟩
    show V + V' = linkLift k r (fderiv ℝ (ι ⟨j, hj⟩ x) e (U + U') + h ⟨j, hj⟩ (x, _)
      (projLinear n N (boxComb (k + 1) v.2 (W.2 + W'.2))))
    have hV : V = _ := congrArg Prod.snd hv
    have hV' : V' = _ := congrArg Prod.snd hv'
    have hlin : boxComb (k + 1) v.2 (W.2 + W'.2) =
        boxComb (k + 1) v.2 W.2 + boxComb (k + 1) v.2 W'.2 :=
      map_add (boxCombₗ (k + 1) v.2) _ _
    rw [hV, hV', hlin]
    simp only [offsetValue, map_add]
    abel
  · intro j e' W pt V b hw
    rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc] at hw ⊢
    obtain ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he₁, hU₁, hv⟩ := hw
    have hsmul : (b • W).1 = extendZero M (b • U) := by
      funext p
      show b * W.1 p = _
      rw [(hU₁ : W.1 = _)]
      simp only [Pi.smul_apply, extendZero, smul_eq_mul]
      split_ifs <;> simp
    refine ⟨hj, e, b • U, ⟨rep, hrep, Submodule.smul_mem _ b hspan⟩, he₁, hsmul,
      Prod.ext (congrArg Prod.fst hv :) ?_⟩
    show b • V = linkLift k r (fderiv ℝ (ι ⟨j, hj⟩ x) e (b • U) + h ⟨j, hj⟩ (x, _)
      (projLinear n N (boxCombₗ (k + 1) v.2 (b • W.2))))
    have hV : V = _ := congrArg Prod.snd hv
    rw [hV]
    simp only [offsetValue, map_smul, map_add, smul_add]
    rfl
  · intro j e' W W' pt pt' V V' hw hw'
    rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc] at hw hw'
    obtain ⟨_, e, U, -, he₁, -, hv⟩ := hw
    obtain ⟨_, e₂, U', -, he₂, -, hv'⟩ := hw'
    obtain rfl : e = e₂ := extendZero_injective M (he₁.symm.trans he₂)
    exact (congrArg Prod.fst hv).trans (congrArg Prod.fst hv').symm
  · intro j w hw p hp
    rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc] at hw
    obtain ⟨_, e, U, -, -, -, hv⟩ := hw
    rw [hv]
    exact ⟨linkEmb_eq_zero (fun q hq ↦ hp ⟨q, hq⟩) _, linkEmb_eq_zero (fun q hq ↦ hp ⟨q, hq⟩) _⟩

/-- The walls are equivariant in the frame. -/
theorem offsetWalls_smul (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) :
    offsetWalls σ ι h ((collarMove k x.1.1, x.1.2), x.2) (g • u) =
      rotWalls g (offsetWalls σ ι h ((collarMove k x.1.1, x.1.2), x.2) u) := by
  have hS' : (x, (pointRotate g v, g • u)) ∈ liftStrata σ β := by
    obtain ⟨p, hp, hv, he⟩ := hS
    exact ⟨p, hp, hv.trans (classMk_pointRotate g v u).symm, he⟩
  have hvec : (pointRotate g v).2 = padSMul g v.2 := funext fun q ↦ by
    rw [pointRotate_snd_apply]
    rfl
  have hval : ∀ j e U b, offsetValue ι h j x (pointRotate g v).2 e U b =
      offsetValue ι h j x v.2 e U (rotBox g⁻¹ b) := fun j e U b ↦ by
    simp only [offsetValue, hvec]
    rw [show boxComb (k + 1) (padSMul g v.2) b = boxComb (k + 1) v.2 (rotBox g⁻¹ b) from
      Structured.Excision.boxComb_padSMul g v.2 b]
  funext j
  ext ⟨⟨e', W⟩, o⟩
  show _ ↔ ((e', (W.1, rotBox g⁻¹ W.2)), o) ∈ offsetWalls σ ι h _ u j
  rw [mem_offsetWalls_iff hk hX hσ hι hS hc, mem_offsetWalls_iff hk hX hσ hι hS'
    ((codim_pointRotate g v).trans hc)]
  refine exists₃_congr fun hj e U ↦ and_congr ?_ ?_
  · exact Structured.Excision.mem_span_smul_iff g u ⟨j, hj⟩ (extendZero M e) W
  · rw [hval]

/-- The offsets use the coordinates of the strata. -/
theorem support_offsetWalls {j : ℕ} {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))}
    (hw : w ∈ offsetWalls σ ι h ((collarMove k x.1.1, x.1.2), x.2) u j) {p : ℕ}
    (hp : p ∉ stratumCoords (k + 1) j) : w.2.1 p = 0 ∧ w.2.2 p = 0 := by
  obtain ⟨hx, -, -⟩ := point_mem hk hσ hS hc
  rw [mem_offsetWalls_iff hk hX hσ hι hS hc] at hw
  obtain ⟨hj, e, U, ⟨rep, hrep, hspan⟩, -, hU₁, hv⟩ := hw
  obtain ⟨he, hUt, -⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU₁
  have hzero : ∀ y : Fin r → ℝ, (linkStrataCoords hr).proj ⟨j, hj⟩ y = y →
      linkEmb (k + 1) k (extendZero r y) p = 0 := fun y hy ↦
    linkEmb_mem_stratumCoords (j := j) (by omega) k.le_succ _
      (fun q hq ↦ StrataSmoothing.extendZero_eq_zero_of_proj_eq_self hr (fun _ h ↦ h.elim) _ hy
        fun hq' ↦ hq hq'.1) hp
  have hfix := hι.support ⟨j, hj⟩ x hx
  rw [hv]
  refine ⟨hzero _ (hfix e he).1, hzero _ ?_⟩
  rw [map_add, (hfix e he).2 _]
  congr 1
  have hd := ((hι.smooth ⟨j, hj⟩).1 x hx).differentiable (by simp) e
  have := fderiv_eq_of_eventuallyEq
    (f := (linkStrataCoords hr).proj ⟨j, hj⟩ ∘ ι ⟨j, hj⟩ x)
    (((linkStrataCoords hr).proj ⟨j, hj⟩).differentiableAt.comp e hd) hd (hfix e he).1
    (eventuallyEq_nhdsWithin_of_eqOn fun e' he' ↦ (hfix e' he').1) hUt
  rwa [fderiv_comp e ((linkStrataCoords hr).proj _).differentiableAt hd,
    ContinuousLinearMap.fderiv] at this

/-- The offsets lie in the orthant, on a corner exactly when their points do. -/
theorem nonneg_and_corner_offsetWalls {j : ℕ}
    {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))}
    (hw : w ∈ offsetWalls σ ι h ((collarMove k x.1.1, x.1.2), x.2) u j) :
    (∀ q < k + 1 - j, 0 ≤ w.2.1 q) ∧ ∀ i : Fin k, j ≤ (i : ℕ) →
      (w.1.1 (radialCoord k i) = 0 ↔ w.2.1 (radialCoord (k + 1) i) = 0) := by
  obtain ⟨hx, -, hu⟩ := point_mem hk hσ hS hc
  rw [mem_offsetWalls_iff hk hX hσ hι hS hc] at hw
  obtain ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he₁, hU₁, hv⟩ := hw
  obtain ⟨he, -, hpos, -⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU₁
  rw [hv, he₁]
  have hcoord : ∀ i : Fin k, (offsetValue ι h ⟨j, hj⟩ x v.2 e U w.1.2.2).1
      (radialCoord (k + 1) i) = (linkStrataCoords hr).radial i (ι ⟨j, hj⟩ x e) := fun i ↦ by
    show linkEmb (k + 1) k (extendZero r (ι ⟨j, hj⟩ x e)) (radialCoord (k + 1) i) = _
    rw [← linkCoord_radialCoord i.isLt k.le_succ, linkEmb_apply_linkCoord k.le_succ,
      StrataSmoothing.extendZero_radialCoord hr, StrataSmoothing.standardCoords_radial]
  refine ⟨fun q hq ↦ ?_, fun i hji ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos q with rfl | hq0
    · refine (linkEmb_eq_zero (fun p hp ↦ ?_) _).ge
      rw [linkCoord_succ le_rfl] at hp
      exact Nat.succ_ne_zero _ hp
    · obtain ⟨i, hji, hiq⟩ := exists_radialCoord_eq (k := k) (j := ⟨j, hj⟩)
        (p := q - 1) (show q - 1 < k - j by omega)
      rw [show q = radialCoord (k + 1) i by unfold radialCoord at hiq ⊢; omega, hcoord]
      exact hι.sign i _ hji x hx e he (hpos i hji)
  · rw [hcoord, StrataSmoothing.extendZero_radialCoord hM,
      ← StrataSmoothing.standardCoords_radial (T := ∅) hM (fun _ h ↦ h.elim) i e]
    have hle : (⟨j, hj⟩ : Fin (k + 1)) ≤ i.castSucc := hji
    have hflip := (hι.flip i _ hle x hx e he).1
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [(linkStrataCoords hM).flip_apply, h0] at hflip
      have := congrArg ((linkStrataCoords hr).radial i) hflip
      simp only [radial_linkStrataCoords_flip, mul_zero, zero_smul, sub_zero] at this
      linarith
    · rw [(linkStrataCoords hr).flip_apply, h0, mul_zero, zero_smul, sub_zero] at hflip
      have := congrArg ((linkStrataCoords hM).radial i)
        (hι.injOn _ x hx (flip_mem_pointLink hu hM hle he) he hflip)
      rw [radial_linkStrataCoords_flip] at this
      linarith

end Point

end IsOffsetData

end CobordismSingularities.Collar
