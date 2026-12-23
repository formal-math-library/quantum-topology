import Canon.CobordismSingularities.Proofs.Excision.CollarDecodeFamily
import Canon.CobordismSingularities.Proofs.Excision.CollarWindow

/-!
# Collar parts are products with configurations of the point datum

A configuration all of whose parts are collar parts at a label with a point of the link, with
compressed top strata, is the product of a configuration of the point datum with this link: its
strata are the collar factor and the top stratum read back, and their collars are those of the
part, as rays over the wall.

## Main results

* `CobordismSingularities.Excision.mem_strata_decodeFamily`: the strata read back.
* `CobordismSingularities.Excision.isConfig_decodeFamily`: they form a configuration.
* `CobordismSingularities.Excision.exists_isProductConfig_of_collarPart`: the decoding.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Collar (pointShape collarBack collarMove moveFrame moveFactor
  wallCoord wallCoord_injective push_apply push_zero collarMove_add IsProductConfig productStrata
  collarBack_collarMove collarBack_eq_zero collarMove_injOn notMem_stratumCoords_top
  codim_pointShape collarMove_single_zero coneFrame mem_coneSet_pointShape_iff)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k l : ℕ} {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ}
  {a : SimplexCategory}

/-- A point with a value of the point datum which uses only the coordinates of the double. -/
def IsPointSupported (z : Point n l × ConfigValue (pointShape n k)) : Prop :=
  (∀ p ∉ stratumCoords (k + 1) k, z.1.1.1 p = 0) ∧
    ∀ q : Fin n, ∀ p ∉ stratumCoords (k + 1) k, (z.2.2 q).1 p = 0

/-- Values of the point datum with the same codimension and frame are equal. -/
theorem configValue_pointShape_ext {v w : ConfigValue (pointShape n k)} (hc : codim v = codim w)
    (hf : v.2 = w.2) : v = w := by
  have : ∀ i, Subsingleton ((pointShape n k).Label i) := fun i ↦
    inferInstanceAs (Subsingleton (PLift _))
  exact Prod.ext (WithTopology.ofTopology_injective _
    (Sigma.ext (Fin.ext hc) (Subsingleton.helim (by rw [Fin.ext hc]) _ _))) hf

/-- A supported point is determined by its codimension and its move. -/
theorem IsPointSupported.eq_of_moveFactor_eq {z z' : Point n l × ConfigValue (pointShape n k)}
    (hz : IsPointSupported z) (hz' : IsPointSupported z') (hc : codim z.2 = codim z'.2)
    (h : moveFactor k z = moveFactor k z') : z = z' := by
  simp only [moveFactor, moveFrame, Prod.ext_iff, funext_iff] at h
  exact Prod.ext (Prod.ext (Prod.ext (collarMove_injOn hz.1 hz'.1 (funext h.1.1.1))
    (funext h.1.1.2)) h.1.2) (configValue_pointShape_ext hc (funext fun q ↦
      Prod.ext (collarMove_injOn (hz.2 q) (hz'.2 q) (funext (h.2 q).1)) (funext (h.2 q).2)))

/-- Moving keeps the radial coordinate of a point. -/
theorem collarMove_apply_zero (v : ℕ → ℝ) : collarMove k v 0 = v 0 :=
  push_apply (wallCoord_injective k) (v ∘ Collar.bulkCoord k) 0

/-- A frame read back is moved to itself when it uses only the coordinates of a collar. -/
theorem moveFrame_backFrame {f : Fin n → Ambient n}
    (hf : ∀ q, ∀ p ∉ collarCoords k, (f q).1 p = 0) : moveFrame k (backFrame k f) = f :=
  funext fun q ↦ Prod.ext (collarMove_collarBack_of_support (hf q)) rfl

variable {τ : StructuredFamily (fieldStructure (configType X)) m K a} {j : Fin (k + 1)}
  {x : X.Label (Fin.last k).succ} (hk : k < n) (hx : X.IsLink (Fin.last k) x)
  (hτ : IsConfig τ) (hprod : ∀ β, IsProductPart x τ β) (hodd : IsTopCompressed τ)
  {zE₀ : StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))) 0}
  (hE : zE₀ ∈ X.link (Fin.last k) x j)
  {C : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - (j : ℕ)))}
  (hCinj : Function.Injective C)
  (hC : ∀ (f : Fin n → Ambient n) (v : Fin (n - (j : ℕ)) → Ambient n),
    (∀ d, IsLinkVector x j zE₀.1.1 f d (v d)) → ∀ u, collarComb hk f u = ∑ d, C u d • v d)

include hk hτ in
/-- Mirror points of the factor carry the same frames. -/
theorem factorDouble_of_fold {e : ℕ → ℝ} {β : Fin m} {u : Point n a.len}
    (hu : u ∈ factorDouble k e (doublePart τ β j)) {c : ℕ → ℝ} (hc : fold 1 c = fold 1 u.1.1) :
    ((c, u.1.2), u.2) ∈ factorDouble k e (doublePart τ β j) ∧
      doubleFrame τ j (overLink k e ((c, u.1.2), u.2)) = doubleFrame τ j (overLink k e u) := by
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  have hrest : ∀ q ≠ 0, c q = u.1.1 q := fun q hq ↦ by
    simpa [fold, hq] using congrFun hc q
  have h0 : c 0 = u.1.1 0 ∨ c 0 = -u.1.1 0 :=
    abs_eq_abs.1 (by simpa [fold] using congrFun hc 0)
  rcases h0 with h0 | h0
  · obtain rfl : c = u.1.1 := funext fun q ↦ by
      rcases eq_or_ne q 0 with rfl | hq
      exacts [h0, hrest q hq]
    exact ⟨hu, rfl⟩
  · obtain ⟨hd, hdv⟩ := (hτ β).doublePart_reflect (j := j) (by omega) hu.2
      (show 0 < k + 1 - (j : ℕ) by omega)
    have hsum : c = u.1.1 + Pi.single 0 (-2 * u.1.1 0) := funext fun q ↦ by
      rcases eq_or_ne q 0 with rfl | hq
      · rw [Pi.add_apply, Pi.single_eq_same, h0]
        ring
      · rw [Pi.add_apply, Pi.single_eq_of_ne hq, add_zero, hrest q hq]
    have hpt : overLink k e ((c, u.1.2), u.2) =
        ((Function.update (overLink k e u).1.1 0 (-(overLink k e u).1.1 0), u.1.2), u.2) := by
      refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
      simp only [overLink, hsum, collarMove_add, collarMove_single_zero, Pi.add_apply]
      rcases eq_or_ne q 0 with rfl | hq
      · rw [Function.update_self, Pi.single_eq_same, collarMove_apply_zero,
          linkEmb_apply_of_mem_collarCoords _ (mem_insert 0 _)]
        ring
      · rw [Function.update_of_ne hq, Pi.single_eq_of_ne hq]
        simp
    have hd' : overLink k e ((c, u.1.2), u.2) ∈ doublePart τ β j := hpt.symm ▸ hd
    refine ⟨⟨fun q hq ↦ ?_, hd'⟩, ?_⟩
    · show c q = 0
      rw [hrest q fun h ↦ hq (h ▸ Or.inl (by omega)), hu.1 q hq]
    · rw [doubleFrame_eq hd', doubleFrame_eq hu.2]
      refine (congrArg (fun v : ConfigValue X ↦ v.2) ?_).trans
        (congrArg (fun v : ConfigValue X ↦ v.2) hdv)
      exact congrArg (doubleValue τ j) (Subtype.ext hpt)

include hτ in
/-- The vectors of the values on the double of the top stratum are tangent to it; those beyond its
dimension vanish. -/
theorem doubleFrame_top (hk : k < n) {β : Fin m} {u : Point n a.len}
    (hu : u ∈ doublePart τ β (k + 1)) :
    LinearIndependent ℝ (fun d : Fin (n - (k + 1)) ↦
      doubleFrame τ (k + 1) u (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, doubleFrame τ (k + 1) u d ∈ verticalTangent (doublePart τ β (k + 1)) u ∧
        (n - (k + 1) ≤ (d : ℕ) → doubleFrame τ (k + 1) u d = 0) := by
  have hpos : ∀ q < k + 1 - (k + 1), 0 ≤ u.1.1 q := fun q hq ↦ absurd hq (by omega)
  obtain ⟨hli, hspan⟩ := (hτ β).span_frame (by omega) hu hpos
  have hc := (hτ β).codim_place hu
  obtain ⟨-, hd⟩ := (hτ β).frame ⟨_, τ.family.mem_total_of_mem_part hu⟩ hu (by
    show ∀ q < k + 1 - codim (doubleValue τ (k + 1) ⟨u, τ.family.mem_total_of_mem_part hu⟩),
      0 ≤ coordPart n (placeCoord n (k + 1) u.1.1) q
    rw [hc, coordPart_placeCoord]
    exact hpos)
  rw [doubleFrame_eq hu]
  have hz : ∀ d : Fin n, n - (k + 1) ≤ (d : ℕ) →
      (doubleValue τ (k + 1) ⟨u, τ.family.mem_total_of_mem_part hu⟩).2 d = 0 :=
    fun d h ↦ (hd d).2 (hc.symm ▸ h)
  refine ⟨hli, fun d ↦ ⟨?_, hz d⟩⟩
  rcases lt_or_ge (d : ℕ) (n - (k + 1)) with h | h
  · rw [← hspan]
    exact Submodule.subset_span ⟨⟨d, h⟩, rfl⟩
  · rw [hz d h]
    exact Submodule.zero_mem _

include hk hx hτ hprod hodd hE hC

omit hprod hodd in
/-- **Frames of the factor.** At a point of the factor in the orthant the frame read back moves to
that of the collar factor, whose vectors are images of the basis vectors under the frame of the
part. -/
theorem exists_mem_factor_frame {β : Fin m} {W : Set (Point n a.len × (Fin n → Ambient n))}
    (hW : ∀ w ∈ W, (∀ p ∉ collarCoords k, w.1.1.1 p = 0) ∧ IsCollarFrame k w.2)
    (hiff : ∀ z, codim z.2 ≤ k → (z ∈ strata τ β ↔ z ∈ productSet x W)) {u : Point n a.len}
    (hu : u ∈ factorDouble k zE₀.1.1.1 (doublePart τ β j)) (hpos : 0 ≤ u.1.1 0) :
    ∃ w ∈ W, w.1 = ((collarMove k u.1.1, u.1.2), u.2) ∧
      moveFrame k (factorFrame k C (doubleFrame τ j (overLink k zE₀.1.1.1 u))) = w.2 := by
  obtain ⟨w, hw, hw₁, hv⟩ := exists_mem_factor_of_mem_factorDouble hk hx (hτ β) hW hiff hE hu hpos
  refine ⟨w, hw, hw₁, moveFrame_factorFrame hk hW hC hw fun d ↦ ?_⟩
  rw [doubleFrame_eq hu.2]
  exact hv d

/-- **The strata read back**: the points whose moves are in the collar factor or the top
stratum. -/
theorem mem_strata_decodeFamily {β : Fin m} {W : Set (Point n a.len × (Fin n → Ambient n))}
    (hW : ∀ w ∈ W, (∀ p ∉ collarCoords k, w.1.1.1 p = 0) ∧ IsCollarFrame k w.2)
    (hiff : ∀ z, codim z.2 ≤ k → (z ∈ strata τ β ↔ z ∈ productSet x W))
    (z : Point n a.len × ConfigValue (pointShape n k)) :
    z ∈ strata (decodeFamily hk hx hτ hprod hodd hE C) β ↔ IsPointSupported z ∧
      ((codim z.2 = k ∧ moveFactor k z ∈ W) ∨ (codim z.2 = k + 1 ∧
        moveFactor k z ∈ (fun z ↦ (z.1, z.2.2)) '' {z | z ∈ strata τ β ∧ codim z.2 = k + 1})) := by
  constructor
  · rintro ⟨p, hp, hz⟩
    set v : ConfigValue (pointShape n k) := decodeValue τ j zE₀.1.1.1 C p
    replace hz : z = ((((foldedCoord p.1.1 v, p.1.2), p.2) : Point n a.len), v) := hz
    subst hz
    rcases mem_decodePart_iff.1 hp with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · have hv : v = _ := decodeValue_of_factor hs
      have hc : codim v = k := by rw [hv]; rfl
      have hfold : foldedCoord p.1.1 v = fold 1 (coordPart n p.1.1) := by
        rw [foldedCoord, hc, Nat.add_sub_cancel_left]
      rw [hfold]
      obtain ⟨hd', hf⟩ := factorDouble_of_fold hk hτ hd (c := fold 1 (coordPart n p.1.1))
        (funext fun q ↦ by simp only [fold, dropPoint]; split_ifs <;> simp)
      obtain ⟨w, hw, hw₁, hw₂⟩ := exists_mem_factor_frame hk hx hτ hE hC hW hiff hd'
        (by simp [fold])
      refine ⟨⟨hd'.1, fun q r hr ↦ ?_⟩, Or.inl ⟨hc, ?_⟩⟩
      · rw [hv]
        unfold factorFrame
        dsimp only
        split_ifs
        exacts [collarBack_eq_zero _ hr, rfl]
      · rw [hf] at hw₂
        convert hw using 1
        exact Prod.ext hw₁.symm (by rw [hv]; exact hw₂)
    · have hv : v = _ := decodeValue_of_wall hs
      have hc : codim v = k + 1 := by rw [hv]; rfl
      have hfold : foldedCoord p.1.1 v = coordPart n p.1.1 := by
        rw [foldedCoord, hc, Nat.sub_self]
        rfl
      rw [hfold]
      refine ⟨⟨fun r hr ↦ hd.1 r (notMem_stratumCoords_top hr), fun q r hr ↦ ?_⟩,
        Or.inr ⟨hc, ?_⟩⟩
      · rw [hv]
        exact collarBack_eq_zero _ hr
      · refine ⟨((((moveWall k (dropPoint p)).1), p.2),
          doubleValue τ (k + 1) ⟨_, τ.family.mem_total_of_mem_part hd.2⟩),
          ⟨⟨placePoint (k + 1) (moveWall k (dropPoint p)), hd.2, ?_⟩,
            (hτ β).codim_place hd.2⟩, ?_⟩
        · show _ = ((((foldedCoord (placeCoord n (k + 1) (collarMove k (coordPart n p.1.1)))
            (doubleValue τ (k + 1) ⟨_, τ.family.mem_total_of_mem_part hd.2⟩), p.1.2), p.2) :
              Point n a.len), _)
          rw [foldedCoord, coordPart_placeCoord, (hτ β).codim_place hd.2, Nat.sub_self]
          rfl
        · refine Prod.ext rfl ?_
          have hsupp : ∀ q, ∀ r ∉ collarCoords k,
              (doubleFrame τ (k + 1) (moveWall k (dropPoint p)) q).1 r = 0 := fun q r hr ↦
            (doublePart_top_support hτ hodd hd.2
              (Or.inl fun h ↦ hr (mem_insert_of_mem _ h))).2 _ ((doubleFrame_top hτ hk hd.2).2 q).1
          show (doubleValue τ (k + 1) ⟨_, τ.family.mem_total_of_mem_part hd.2⟩).2 = moveFrame k v.2
          rw [hv]
          exact ((moveFrame_backFrame hsupp).trans (doubleFrame_eq hd.2)).symm
  · rintro ⟨hz, ⟨hc, hm⟩ | ⟨hc, zT, ⟨hzT, hcT⟩, hm⟩⟩
    · obtain ⟨hpos, hd, hv⟩ :=
        exists_mem_doublePart_of_mem_factor hk (hτ β) hW hiff hE hm hx
      have hback : collarBack k (collarMove k z.1.1.1) = z.1.1.1 := collarBack_collarMove hz.1
      simp only [moveFactor, hback] at hd hv hpos
      rw [collarMove_apply_zero] at hpos
      have hu : z.1 ∈ factorDouble k zE₀.1.1.1 (doublePart τ β j) := ⟨hz.1, hd⟩
      have hp : placePoint k z.1 ∈ decodePart τ j zE₀.1.1.1 β :=
        mem_decodePart_iff.2 (Or.inl ⟨isStandIn_placeCoord hk.le _, by
          rwa [show dropPoint (placePoint k z.1) = z.1 from
            Prod.ext (Prod.ext (coordPart_placeCoord k _) rfl) rfl]⟩)
      refine ⟨placePoint k z.1, hp, ?_⟩
      set v : ConfigValue (pointShape n k) := decodeValue τ j zE₀.1.1.1 C (placePoint k z.1)
      change z = ((((foldedCoord (placePoint k z.1).1.1 v, z.1.1.2), z.1.2) : Point n a.len), v)
      have hval : v = _ := decodeValue_of_factor (isStandIn_placeCoord hk.le z.1.1.1)
      have hvc : codim v = k := by rw [hval]; rfl
      have hf : v.2 = z.2.2 := by
        rw [hval]
        show factorFrame k C (doubleFrame τ j (overLink k zE₀.1.1.1
          (dropPoint (placePoint k z.1)))) = z.2.2
        rw [show dropPoint (placePoint k z.1) = z.1 from
          Prod.ext (Prod.ext (coordPart_placeCoord k _) rfl) rfl]
        have hf := moveFrame_factorFrame hk hW hC hm
          (v := doubleFrame τ j (overLink k zE₀.1.1.1 z.1)) fun d ↦ by
            rw [doubleFrame_eq hd]
            exact hv d
        funext q
        have hq : moveFrame k (factorFrame k C (doubleFrame τ j (overLink k zE₀.1.1.1 z.1))) q =
            moveFrame k z.2.2 q := congrFun hf q
        simp only [moveFrame, Prod.ext_iff] at hq
        refine Prod.ext (collarMove_injOn (fun r hr ↦ ?_) (hz.2 q) hq.1) hq.2
        unfold factorFrame
        split_ifs
        exacts [collarBack_eq_zero _ hr, rfl]
      refine Prod.ext ?_ (configValue_pointShape_ext (hc.trans hvc.symm) hf.symm)
      rw [foldedCoord, hvc, Nat.add_sub_cancel_left]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      show z.1.1.1 = fold 1 (coordPart n (placeCoord n k z.1.1.1))
      rw [coordPart_placeCoord, fold_eq_self fun q hq ↦ (Nat.lt_one_iff.1 hq) ▸ hpos]
    · obtain ⟨⟨yT, tT⟩, sT⟩ := zT.1
      obtain ⟨hTs, hTf⟩ := (hτ β).strata_support (by omega) hzT
      obtain ⟨hd, hdv⟩ := (hτ β).exists_mem_of_strata
        (y := placeCoord n (k + 1) zT.1.1.1) (t := zT.1.1.2) (s := zT.1.2) (v := zT.2)
        (hcT.symm ▸ isStandIn_placeCoord (Nat.succ_le_of_lt hk) _) (by
          rw [foldedCoord, coordPart_placeCoord, hcT, Nat.sub_self]
          exact hzT)
      simp only [moveFactor, Prod.ext_iff] at hm
      have hy : collarMove k z.1.1.1 = zT.1.1.1 := hm.1.1.1.symm
      have hmv : moveWall k z.1 = zT.1 :=
        Prod.ext (Prod.ext hy hm.1.1.2.symm) hm.1.2.symm
      have hd' : moveWall k z.1 ∈ doublePart τ β (k + 1) := hmv.symm ▸ hd
      have hdv' : (doubleValue τ (k + 1) ⟨_, τ.family.mem_total_of_mem_part hd'⟩) = zT.2 := by
        refine Eq.trans ?_ hdv
        exact congrArg (value τ) (Subtype.ext (congrArg (placePoint (k + 1)) hmv))
      have hu : z.1 ∈ wallBack k (doublePart τ β (k + 1)) := by
        refine ⟨fun r hr ↦ ?_, hd'⟩
        rw [← collarBack_collarMove hz.1]
        exact collarBack_eq_zero_of_compressed
          (fun q hq ↦ (doublePart_top_support hτ hodd hd' hq).1) hr
      have hs : IsStandIn n (k + 1) (placePoint (k + 1) z.1).1.1 :=
        isStandIn_placeCoord (Nat.succ_le_of_lt hk) _
      have hp : placePoint (k + 1) z.1 ∈ decodePart τ j zE₀.1.1.1 β :=
        mem_decodePart_iff.2 (Or.inr ⟨hs, by
          rwa [show dropPoint (placePoint (k + 1) z.1) = z.1 from
            Prod.ext (Prod.ext (coordPart_placeCoord _ _) rfl) rfl]⟩)
      refine ⟨placePoint (k + 1) z.1, hp, ?_⟩
      set v : ConfigValue (pointShape n k) :=
        decodeValue τ j zE₀.1.1.1 C (placePoint (k + 1) z.1)
      change z = ((((foldedCoord (placePoint (k + 1) z.1).1.1 v, z.1.1.2), z.1.2) :
        Point n a.len), v)
      have hval : v = _ := decodeValue_of_wall hs
      have hvc : codim v = k + 1 := by rw [hval]; rfl
      have hf : v.2 = z.2.2 := by
        rw [hval]
        show backFrame k (doubleFrame τ (k + 1)
          (moveWall k (dropPoint (placePoint (k + 1) z.1)))) = z.2.2
        rw [show dropPoint (placePoint (k + 1) z.1) = z.1 from
          Prod.ext (Prod.ext (coordPart_placeCoord _ _) rfl) rfl, doubleFrame_eq hd', hdv', hm.2]
        exact funext fun q ↦ Prod.ext (collarBack_collarMove (hz.2 q)) rfl
      refine Prod.ext ?_ (configValue_pointShape_ext (hc.trans hvc.symm) hf.symm)
      rw [foldedCoord, hvc, Nat.sub_self]
      exact Prod.ext (Prod.ext (coordPart_placeCoord (k + 1) z.1.1.1).symm rfl) rfl

include hCinj

/-- **The family read back is a configuration** of the point datum. -/
theorem isConfig_decodeFamily : IsConfig (decodeFamily hk hx hτ hprod hodd hE C) := by
  intro β
  obtain ⟨hlabel, W, hW, hiff⟩ := hprod β
  set σ := decodeFamily hk hx hτ hprod hodd hE C
  have hmem : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
      (IsStandIn n k p.1.1.1 ∧ codim (value σ p) = k ∧
        dropPoint p.1 ∈ factorDouble k zE₀.1.1.1 (doublePart τ β j)) ∨
      (IsStandIn n (k + 1) p.1.1.1 ∧ codim (value σ p) = k + 1 ∧
        dropPoint p.1 ∈ wallBack k (doublePart τ β (k + 1))) := fun p hp ↦ by
    change _ ∧ codim (decodeValue τ j zE₀.1.1.1 C p.1) = _ ∧ _ ∨
      _ ∧ codim (decodeValue τ j zE₀.1.1.1 C p.1) = _ ∧ _
    rcases mem_decodePart_iff.1 hp with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inl ⟨hs, by rw [decodeValue_of_factor hs]; rfl, hd⟩
    · exact Or.inr ⟨hs, by rw [decodeValue_of_wall hs]; rfl, hd⟩
  refine ⟨⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp q hq ↦ ?_⟩, fun p hp hpos ↦ ?_,
    fun i q₀ hq₀ ↦ ?_⟩
  · rcases hmem p hp with ⟨hs, hc, -⟩ | ⟨hs, hc, -⟩ <;> rwa [hc]
  · rcases hmem p hp with ⟨hs, hc, hd⟩ | ⟨hs, hc, hd⟩
    · rw [hc] at hy
      unfold foldedCoord at hfold
      rw [hc, Nat.add_sub_cancel_left] at hfold
      obtain ⟨hd', hf⟩ := factorDouble_of_fold hk hτ hd (c := coordPart n y) hfold
      refine ⟨mem_decodePart_iff.2 (Or.inl ⟨hy, hd'⟩), ?_⟩
      show decodeValue τ j zE₀.1.1.1 C ((y, p.1.1.2), p.1.2) = decodeValue τ j zE₀.1.1.1 C p.1
      rw [decodeValue_of_factor hs, decodeValue_of_factor (p := ((y, p.1.1.2), p.1.2)) hy]
      exact congrArg (fun f ↦ (_, factorFrame k C f)) hf
    · rw [hc] at hy
      unfold foldedCoord at hfold
      rw [hc, Nat.sub_self] at hfold
      have heq : dropPoint ((y, p.1.1.2), p.1.2) = dropPoint p.1 :=
        Prod.ext (Prod.ext (funext fun q ↦ by simpa [fold, dropPoint] using congrFun hfold q) rfl)
          rfl
      refine ⟨mem_decodePart_iff.2 (Or.inr ⟨hy, heq.symm ▸ hd⟩), ?_⟩
      show decodeValue τ j zE₀.1.1.1 C ((y, p.1.1.2), p.1.2) = decodeValue τ j zE₀.1.1.1 C p.1
      rw [decodeValue_of_wall hs, decodeValue_of_wall (p := ((y, p.1.1.2), p.1.2)) hy, heq]
  · rcases hmem p hp with ⟨-, hc, hd⟩ | ⟨-, hc, hd⟩ <;>
      exact hd.1 q (by rwa [hc] at hq)
  · rcases hmem p hp with ⟨hs, hc, hd⟩ | ⟨hs, hc, hd⟩
    · have hval : value σ p = _ := decodeValue_of_factor (τ := τ) (C := C) hs
      rw [hc, Nat.add_sub_cancel_left] at hpos
      obtain ⟨w, hw, hw₁, hw₂⟩ := exists_mem_factor_frame hk hx hτ hE hC hW hiff hd
        (hpos 0 zero_lt_one)
      obtain ⟨w', hw', hw₁', hv⟩ :=
        exists_mem_factor_of_mem_factorDouble hk hx (hτ β) hW hiff hE hd (hpos 0 zero_lt_one)
      obtain rfl : w' = w := Prod.ext (hw₁'.trans hw₁.symm) <| by
        rw [← hw₂]
        exact (moveFrame_factorFrame hk hW hC hw' fun d ↦ by
          rw [doubleFrame_eq hd.2]; exact hv d).symm
      set f := factorFrame k C (doubleFrame τ j (overLink k zE₀.1.1.1 (dropPoint p.1)))
      have hf2 : (value σ p).2 = f := by rw [hval]
      have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
      have hne : fold (k - j) zE₀.1.1.1 = zE₀.1.1.1 :=
        Collar.fold_of_mem_linkPositions hx ⟨zE₀, hE, rfl⟩
      have hover : ∀ q < k + 1 - (j : ℕ),
          0 ≤ (overLink k zE₀.1.1.1 (dropPoint p.1)).1.1 q := fun q hq ↦ by
        have h := congrFun (Collar.fold_collarMove_add hjk hd.1 zE₀.1.1.1) q
        rw [hne, fold_eq_self (c := 1) (x := (dropPoint p.1).1.1)
          fun r hr ↦ (Nat.lt_one_iff.1 hr) ▸ hpos 0 zero_lt_one] at h
        simp only [overLink]
        rw [← h, fold, if_pos hq]
        exact abs_nonneg _
      obtain ⟨hinj, hrange⟩ := (hτ β).range_frameMap (by omega) hd.2 hover
      set φ := (frameMap j (doubleValue τ j ⟨_, τ.family.mem_total_of_mem_part hd.2⟩)).toLinearMap
      have hw2 : ∀ (q : Fin n) (hq : (q : ℕ) < n - (k + 1) + 1),
          w'.2 q = φ (C (EuclideanSpace.single ⟨q, hq⟩ 1)) := fun q hq ↦ by
        have h := hC w'.2 _ hv (EuclideanSpace.single ⟨q, hq⟩ 1)
        rw [collarComb, Finset.sum_eq_single ⟨(q : ℕ), hq⟩ (fun r _ hr ↦ by simp [hr])
          (by simp)] at h
        rw [ContinuousLinearMap.coe_coe, frameMap_apply, ← h]
        simp
      have hf0 : ∀ q : Fin n, n - k ≤ (q : ℕ) → f q = 0 := fun q hq ↦
        dif_neg (by omega)
      rw [hf2, hc]
      refine ⟨?_, fun q ↦ ⟨?_, hf0 q⟩⟩
      · refine LinearIndependent.of_comp (Collar.moveVector n k) ?_
        have hli : LinearIndependent ℝ
            fun q : Fin (n - (k + 1) + 1) ↦ φ (C (EuclideanSpace.single q 1)) := by
          refine LinearIndependent.map' ?_ (φ.comp C)
            (LinearMap.ker_eq_bot.2 (hinj.comp hCinj))
          have hb := (EuclideanSpace.basisFun (Fin (n - (k + 1) + 1)) ℝ).toBasis.linearIndependent
          rwa [show ⇑(EuclideanSpace.basisFun (Fin (n - (k + 1) + 1)) ℝ).toBasis =
            fun q ↦ EuclideanSpace.single q (1 : ℝ) from funext fun q ↦ by simp] at hb
        have h := hli.comp (Fin.cast (show n - k = n - (k + 1) + 1 by omega))
          (Fin.cast_injective _)
        convert h using 1
        funext q
        refine (congrFun hw₂ (q.castLE (Nat.sub_le n k))).trans ?_
        exact hw2 _ (by simp; omega)
      · rw [← σ.family.verticalTangent_part hp]
        rcases lt_or_ge (q : ℕ) (n - (k + 1) + 1) with hq | hq
        · refine liftVector_mem_verticalTangent_decodePart hk hx hτ hprod hodd hE (i := 0)
            ⟨hs, hd⟩ ?_
          refine mem_verticalTangent_factorDouble hk hx (hτ β) hW hiff hE hd (fun r hr ↦ ?_) ?_
          · show (factorFrame k C _ q).1 r = 0
            rw [factorFrame, dif_pos hq]
            exact collarBack_eq_zero _ hr
          · have h : moveFrame k f q = φ (C (EuclideanSpace.single ⟨q, hq⟩ 1)) :=
              (congrFun hw₂ q).trans (hw2 q hq)
            rw [← hrange]
            exact ⟨_, h.symm⟩
        · rw [hf0 q (by omega), show liftVector (n := n) 0 = 0 from
            Prod.ext (funext fun r ↦ by simp [liftVector]) rfl]
          exact Submodule.zero_mem _
    · have hval : value σ p = _ := decodeValue_of_wall (τ := τ) (C := C) hs
      obtain ⟨hli, hfr⟩ := doubleFrame_top hτ hk hd.2
      set g := doubleFrame τ (k + 1) (moveWall k (dropPoint p.1))
      have hg : ∀ q, ∀ r, (r ∉ stratumCoords (k + 1) (k + 1) ∨ r ∈ oddCollarCoords k) →
          (g q).1 r = 0 := fun q r hr ↦
        (doublePart_top_support hτ hodd hd.2 hr).2 _ (hfr q).1
      have hmove : moveFrame k (backFrame k g) = g :=
        moveFrame_backFrame fun q r hr ↦ hg q r (Or.inl fun h ↦ hr (mem_insert_of_mem _ h))
      have hf2 : (value σ p).2 = backFrame k g := by rw [hval]
      rw [hf2, hc]
      refine ⟨LinearIndependent.of_comp (Collar.moveVector n k) ?_, fun q ↦ ⟨?_, fun hq ↦ ?_⟩⟩
      · convert hli using 1
        funext q
        exact congrFun hmove _
      · rw [← σ.family.verticalTangent_part hp]
        refine liftVector_mem_verticalTangent_decodePart hk hx hτ hprod hodd hE (i := 1)
          ⟨hs, hd⟩ ?_
        refine mem_verticalTangent_wallBack
          (fun u hu r hr ↦ (doublePart_top_support hτ hodd hu hr).1) hd
          (fun r hr ↦ collarBack_eq_zero_of_compressed (hg q) hr) ?_
        show moveFrame k (backFrame k g) q ∈ _
        rw [hmove]
        exact (hfr q).1
      · show (collarBack k (g q).1, (g q).2) = 0
        rw [show g q = 0 from (hfr q).2 hq]
        exact Prod.ext (push_zero (Collar.bulkCoord_injective k)) rfl
  · rcases eq_or_ne i (Fin.last k) with rfl | hi
    · obtain ⟨O, hO, hqO, c, hc, hwin⟩ :=
        exists_window_coneFactor hk hx (hτ β) hlabel hW hiff ⟨zE₀, hE⟩ hq₀
      refine ⟨O, hO, hqO, c, hc, fun z hzO hzk hzc ↦ ?_⟩
      have hcz : codim z.2 = k := by
        have : codim z.2 ≤ k := by simpa using hzk
        rcases codim_pointShape z.2 with h | h <;> omega
      have hrad : radialCoord (k + 1) k = 0 := by simp [radialCoord]
      simp only [Fin.val_last, hrad] at hzc
      have htop : moveFactor k '' {z | z ∈ strata σ β ∧ codim z.2 = k + 1} =
          (fun z ↦ (z.1, z.2.2)) '' {z | z ∈ strata τ β ∧ codim z.2 = k + 1} := by
        refine subset_antisymm ?_ fun w hw ↦ ?_
        · rintro _ ⟨zS, ⟨hzS, hcS⟩, rfl⟩
          rcases ((mem_strata_decodeFamily hk hx hτ hprod hodd hE hC hW hiff zS).1 hzS).2 with
            ⟨h, -⟩ | ⟨-, h⟩
          · omega
          · exact h
        · obtain ⟨zT, ⟨hzT, hcT⟩, rfl⟩ := hw
          obtain ⟨hTs, hTf⟩ := (hτ β).strata_support (by omega) hzT
          rw [hcT] at hTs hTf
          have hTc : ∀ r ∉ collarCoords k, zT.1.1.1 r = 0 := fun r hr ↦
            hTs r fun h ↦ hr (mem_insert_of_mem _ h)
          let zS : Point n a.len × ConfigValue (pointShape n k) :=
            (((collarBack k zT.1.1.1, zT.1.1.2), zT.1.2),
              (WithTopology.toTopology ⊥ ⟨(Fin.last k).succ, ⟨k.le_succ⟩⟩, backFrame k zT.2.2))
          have hmv : moveFactor k zS = (zT.1, zT.2.2) :=
            Prod.ext (Prod.ext (Prod.ext (collarMove_collarBack_of_support hTc) rfl) rfl)
              (moveFrame_backFrame fun q r hr ↦
                (hTf q).1 r fun h ↦ hr (mem_insert_of_mem _ h))
          refine ⟨zS, ⟨(mem_strata_decodeFamily hk hx hτ hprod hodd hE hC hW hiff zS).2
            ⟨⟨fun r hr ↦ collarBack_eq_zero _ hr, fun q r hr ↦ collarBack_eq_zero _ hr⟩,
              Or.inr ⟨rfl, zT, ⟨hzT, hcT⟩, hmv.symm⟩⟩, rfl⟩, hmv⟩
      have hwz : moveFactor k z ∈ W ↔
          moveFactor k z ∈ moveFactor k '' coneSet (Fin.last k) (strata σ β) := by
        rw [image_moveFactor_coneSet hk, htop]
        refine hwin _ hzO ?_
        show collarMove k z.1.1.1 0 < c
        rwa [collarMove_apply_zero]
      have hcone : ∀ z' ∈ coneSet (Fin.last k) (strata σ β),
          IsPointSupported z' ∧ codim z'.2 = k := fun z' hz' ↦ by
        obtain ⟨hc', zS, hzS, -, b, -, h₁, h₂⟩ :=
          (mem_coneSet_pointShape_iff hk).1 hz'
        obtain ⟨hs, -⟩ := (mem_strata_decodeFamily hk hx hτ hprod hodd hE hC hW hiff zS).1 hzS
        simp only [Prod.ext_iff] at h₁
        have hsingle : ∀ (b : ℝ), ∀ r ∉ stratumCoords (k + 1) k,
            (Pi.single 0 b : ℕ → ℝ) r = 0 := fun b r hr ↦
          Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
            (fun h : r = 0 ↦ hr (by rw [h]; exact zero_mem_stratumCoords le_rfl)) b
        refine ⟨⟨fun r hr ↦ ?_, fun q r hr ↦ ?_⟩, hc'⟩
        · rw [h₁.1.1, Pi.add_apply, hsingle b r hr, hs.1 r hr, add_zero]
        · rw [h₂, coneFrame]
          split_ifs
          exacts [hs.2 q r hr, hsingle 1 r hr, rfl]
      rw [mem_strata_decodeFamily hk hx hτ hprod hodd hE hC hW hiff]
      constructor
      · rintro ⟨hz, ⟨-, hm⟩ | ⟨h, -⟩⟩
        · obtain ⟨z', hz', he⟩ := hwz.1 hm
          obtain rfl : z' = z :=
            (hcone z' hz').1.eq_of_moveFactor_eq hz ((hcone z' hz').2.trans hcz.symm) he
          exact hz'
        · omega
      · exact fun hz ↦ ⟨(hcone z hz).1, Or.inl ⟨hcz, hwz.2 ⟨z, hz, rfl⟩⟩⟩
    · have hik : (i : ℕ) < k := Fin.val_lt_last hi
      refine ⟨univ, isOpen_univ, trivial, 1, one_pos, fun z _ hz _ ↦ ?_⟩
      rcases codim_pointShape z.2 with h | h <;> omega

omit hk hx hτ hprod hodd hE hC hCinj

/-- **Decoding.** A configuration of collar parts at a label whose link has a point, with
compressed top strata, is the product of a configuration of the point datum with this link. -/
theorem exists_isProductConfig_of_collarPart (hk : k < n) (hx : X.IsLink (Fin.last k) x)
    (hne : ∃ j : Fin (k + 1), (X.link (Fin.last k) x j).Nonempty) (hτ : IsConfig τ)
    (hprod : ∀ β, IsProductPart x τ β) (hodd : IsTopCompressed τ) :
    ∃ σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a,
      IsConfig σ ∧ IsProductConfig x σ τ := by
  obtain ⟨j, zE₀, hE⟩ := hne
  obtain ⟨r, P, hP₀⟩ := Collar.exists_linkPiece_link X (Fin.last k) x hx hk j
  have hP : X.link (Fin.last k) x j = P.graph k ∩ {z | z.1.1 ∈ Prod.snd ⁻¹'
      {y : (Fin n → ℝ) × HigherBord.ExtSimplex 0 |
        (∀ a : Fin n, (a : ℕ) < k → y.1 a = 1 / 2) ∧
          y ∈ HigherBord.boxFamily (linkIntervals n k)}} := hP₀
  obtain ⟨C, hCinj, hC⟩ := exists_collarFrame_coeff P hP hk (xE := zE₀.1.1) ⟨zE₀, hE, rfl⟩
  refine ⟨decodeFamily hk hx hτ hprod hodd hE C,
    isConfig_decodeFamily hk hx hτ hprod hodd hE hCinj hC, rfl, fun β ↦ ?_⟩
  obtain ⟨hlabel, W, hW, hiff⟩ := hprod β
  have key := mem_strata_decodeFamily hk hx hτ hprod hodd hE hC hW hiff
  set σ := decodeFamily hk hx hτ hprod hodd hE C
  have hfactor : moveFactor k '' {zS | zS ∈ strata σ β ∧ codim zS.2 = k} = W := by
    refine subset_antisymm ?_ fun w hw ↦ ?_
    · rintro _ ⟨zS, ⟨hzS, hcS⟩, rfl⟩
      rcases ((key zS).1 hzS).2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    · let zS : Point n a.len × ConfigValue (pointShape n k) :=
        (((collarBack k w.1.1.1, w.1.1.2), w.1.2),
          (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, ⟨le_rfl⟩⟩, backFrame k w.2))
      have hmv : moveFactor k zS = w :=
        Prod.ext (Prod.ext (Prod.ext (collarMove_collarBack_of_support (hW w hw).1) rfl) rfl)
          (moveFrame_backFrame fun q ↦ ((hW w hw).2 q).1)
      exact ⟨zS, ⟨(key zS).2 ⟨⟨fun r hr ↦ collarBack_eq_zero _ hr,
        fun q r hr ↦ collarBack_eq_zero _ hr⟩, Or.inl ⟨rfl, hmv.symm ▸ hw⟩⟩, rfl⟩, hmv⟩
  ext z
  rw [productStrata, hfactor, mem_union, mem_ofPred_eq]
  constructor
  · intro hz
    rcases le_or_gt (codim z.2) k with hc | hc
    · exact Or.inr ((hiff z hc).1 hz)
    · have hl := hlabel z hz hc
      have hcz : codim z.2 = k + 1 := by rw [codim, hl]; rfl
      obtain ⟨hs, hf⟩ := (hτ β).strata_support (by omega) hz
      rw [hcz] at hs hf
      have hmv : moveFactor k ((((collarBack k z.1.1.1, z.1.1.2), z.1.2),
          (WithTopology.toTopology ⊥ ⟨(Fin.last k).succ, ⟨k.le_succ⟩⟩, backFrame k z.2.2)) :
            Point n a.len × ConfigValue (pointShape n k)) = (z.1, z.2.2) :=
        Prod.ext (Prod.ext (Prod.ext (collarMove_collarBack_of_support fun r hr ↦
          hs r fun h ↦ hr (mem_insert_of_mem _ h)) rfl) rfl)
          (moveFrame_backFrame fun q r hr ↦ (hf q).1 r fun h ↦ hr (mem_insert_of_mem _ h))
      exact Or.inl ⟨hl, _, (key _).2 ⟨⟨fun r hr ↦ collarBack_eq_zero _ hr,
        fun q r hr ↦ collarBack_eq_zero _ hr⟩, Or.inr ⟨rfl, z, ⟨hz, hcz⟩, hmv.symm⟩⟩, rfl,
        hmv.symm⟩
  · rintro (⟨hl, zS, hzS, hcS, he⟩ | hz)
    · rcases ((key zS).1 hzS).2 with ⟨h, -⟩ | ⟨-, zT, ⟨hzT, hcT⟩, hm⟩
      · omega
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (he.trans hm.symm)
        have hT := hlabel zT hzT (by omega)
        rwa [show z = zT from Prod.ext h₁ (Prod.ext
          (WithTopology.ofTopology_injective _ (hl.trans hT.symm)) h₂)]
    · exact (hiff z (codim_le_of_mem_productSet hz)).2 hz

end CobordismSingularities.Excision
