import Canon.CobordismSingularities.Proofs.Excision.CollarDecode
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowFamily

/-!
# The strata of the family of classes under a collar family

The family lifts to the points of the collar under the points of the collar family, with the
recorded representatives read back, and to the deepest stratum read back.  So, moved near the
deepest stratum, it is the shadow of the collar family.

## Main results

* `CobordismSingularities.Collar.mem_liftStrata_shadowFamily_lower`: the lifts over the collar.
* `CobordismSingularities.Collar.mem_liftStrata_shadowFamily_top`: the lifts on the wall.
* `CobordismSingularities.Collar.isShadow_shadowFamily`: it is the shadow.
-/

open Set Function Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (IsStandIn backFrame collarCoords coordPart
  coordPart_placeCoord dropPoint fold foldedCoord isStandIn_placeCoord moveWall placeCoord
  placePoint wallBack oddCollarCoords collarBack_eq_zero_of_compressed
  collarMove_collarBack_of_support moveFrame_backFrame verticalTangent_apply_eq_zero)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep StratumValue IsLinkData
  IsCollarFamily IsConfig collarType doublePart doubleValue forgetCollar mkValue
  foldedCoord_eq_coordPart)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k l : ℕ}

/-- The projection of a point of the collar folds the top radial. -/
theorem readCollar_shadowPoint {u : Point n l} (hu : ∀ q ∉ stratumCoords (k + 1) k, u.1.1 q = 0) :
    readCollar k (shadowPoint k u) = ((fold 1 u.1.1, u.1.2), u.2) := by
  refine Prod.ext (Prod.ext (collarBack_collarMove fun q hq ↦ ?_) rfl) rfl
  simp only [fold, hu q hq, abs_zero, ite_self]

/-- A point of the collar is read back to the folded projection. -/
theorem readCollar_collarPoint (k : ℕ) (p : Point n l) :
    readCollar k (Excision.collarPoint k p) =
      ((fold 1 (readCollar k (dropPoint p)).1.1, p.1.2), p.2) := by
  have h := collarPoint_placePoint (n := n) k 0 (dropPoint p)
  rw [show Excision.collarPoint k (placePoint 0 (dropPoint p)) = Excision.collarPoint k p by
    simp [Excision.collarPoint, placePoint, dropPoint, coordPart_placeCoord]] at h
  rw [h]
  exact readCollar_shadowPoint fun q hq ↦ collarBack_eq_zero _ hq

/-- The point of the collar moves back to itself. -/
theorem shadowPoint_readCollar_collarPoint (k : ℕ) (p : Point n l) :
    shadowPoint k (readCollar k (Excision.collarPoint k p)) = Excision.collarPoint k p := by
  have h := collarPoint_placePoint (n := n) k 0 (dropPoint p)
  rw [show Excision.collarPoint k (placePoint 0 (dropPoint p)) = Excision.collarPoint k p by
    simp [Excision.collarPoint, placePoint, dropPoint, coordPart_placeCoord]] at h
  rw [readCollar_collarPoint, h]
  simp only [shadowPoint]
  refine Prod.ext (Prod.ext (congrArg (collarMove k) (funext fun q ↦ ?_)) rfl) rfl
  simp only [fold]
  split_ifs <;> simp

variable {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a} {β : Fin m}
  (hk : k < n) (hX : IsLinkData X) (hσ : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)
  (hodd : IsTopCompressed (forgetCollar τ))

include hσ

/-- A point of a collar family over the collar lies under a point of the projection. -/
theorem readCollar_collarPoint_mem (hk : k < n) {q : τ.family.total}
    (hq : q.1 ∈ τ.family.part β)
    (hc : Structured.Excision.codim (value (forgetCollar τ) q) ≤ k) :
    readCollar k (Excision.collarPoint k q.1) ∈ shadowDouble τ β := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1),
      Structured.Excision.codim (value (forgetCollar τ) q) = (j : ℕ) :=
    ⟨⟨_, Nat.lt_succ_of_le hc⟩, rfl⟩
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  obtain ⟨hd, -⟩ := (hσ β).place_dropPoint (hjk.trans hk.le) hq hj
  have hff : ∀ x : ℕ → ℝ, fold (k + 1 - (j : ℕ)) (fold (k + 1 - (j : ℕ)) x) =
      fold (k + 1 - (j : ℕ)) x := fun x ↦ funext fun r ↦ by
    simp only [fold]
    split_ifs <;> simp
  obtain ⟨hd', -⟩ := mem_doublePart_of_fold (hjk.trans hk.le) hσ hd
    (c := fold (k + 1 - (j : ℕ)) (dropPoint q.1).1.1) (hff _)
  refine mem_iUnion.2 ⟨j, _, hd', ?_⟩
  rw [readCollar_collarPoint]
  exact Prod.ext (Prod.ext (collarBack_fold hjk _) rfl) rfl

include hodd

/-- The vectors on the deepest stratum avoid the odd coordinates. -/
theorem vec_top_eq_zero (hk : k < n) {q : τ.family.total} (hq : q.1 ∈ τ.family.part β)
    {r : StratumRep X (Fin.last k).succ}
    (hr : value (forgetCollar τ) q = mkValue (Fin.last k).succ r) (d : Fin n) {p : ℕ}
    (hp : p ∉ stratumCoords (k + 1) (k + 1) ∨ p ∈ oddCollarCoords k) : (r.vec d).1 p = 0 := by
  have hcod : Structured.Excision.codim (value (forgetCollar τ) q) = k + 1 := by rw [hr]; rfl
  rcases lt_or_ge (d : ℕ) (n - (k + 1)) with hd | hd
  · obtain ⟨hD, hv⟩ := (hσ β).place_dropPoint hk hq hcod
    obtain ⟨-, hspan⟩ := (hσ β).span_vec (j := (Fin.last k).succ) hk hD
      (fun p hp ↦ absurd hp (by simp)) (r := r) (hv.trans hr)
    exact verticalTangent_apply_eq_zero (fun x hx ↦ doublePart_top_eq_zero hσ hodd hx hp) hD
      (hspan ▸ Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩)
  · obtain ⟨-, hv, -⟩ := (hσ β).frame q hq (fun p hp ↦ absurd hp (by rw [hcod]; omega)) _ r hr
    rw [(hv d).2 hd]
    rfl

include hk hX hτ

/-- **The lifts over the collar** are the recorded representatives read back. -/
theorem mem_liftStrata_shadowFamily_lower
    {z : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)} :
    (z ∈ liftStrata (shadowFamily hk hX hσ hτ hodd) β ∧ Excision.codim z.2.1 = k) ↔
      ∃ (q : τ.family.total) (r : StratumRep X (Fin.last k).succ), q.1 ∈ τ.family.part β ∧
        (value τ q).2.get = some (Quotient.mk _ r) ∧
        z = (readCollar k (Excision.collarPoint k q.1),
          ((shadowLabel n (Fin.last k).castSucc le_rfl, backFrame k r.vec), r.frame)) := by
  constructor
  · rintro ⟨⟨p, hp, hv, he⟩, hc⟩
    have hp' : p ∈ shadowPart τ β := hp
    obtain ⟨v, hv'⟩ := exists_isShadowValue hσ hτ hp'
    rw [shadowFamily_value_eq hk hX hσ hτ hodd hv'] at hv
    rcases hv' with ⟨hs, q, c, hq, hget, hcol, rfl⟩ | ⟨-, -, c, -, rfl⟩
    · obtain ⟨r₀, rfl⟩ := Quotient.exists_rep c
      obtain ⟨r, hr, h₁, h₂⟩ := exists_of_shadowClass_eq hv
      refine ⟨q, r, hq, hget.trans (congrArg some hr.symm),
        Prod.ext (he.trans ?_) (Prod.ext h₁ h₂)⟩
      rcases mem_shadowPart_iff.1 hp' with ⟨-, hd⟩ | ⟨hs', -⟩
      · rw [hcol, readCollar_shadowPoint fun r hr ↦ by
          obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hd
          rw [← hx]
          exact collarBack_eq_zero _ hr]
        show (((foldedCoord p.1.1 z.2.1, p.1.2), p.2) : Point n a.len) = _
        rw [foldedCoord, hc, Nat.add_sub_cancel_left]
        rfl
      · exact absurd hs' (not_isStandIn_succ hs)
    · obtain ⟨r₀, rfl⟩ := Quotient.exists_rep c
      rw [shadowClass_mk] at hv
      have h := codim_eq_of_classMk_eq hv
      rw [hc] at h
      exact absurd h (show (k + 1 : ℕ) ≠ k by omega)
  · rintro ⟨q, r, hq, hget, rfl⟩
    refine ⟨?_, rfl⟩
    set u := readCollar k (Excision.collarPoint k q.1) with hu
    have hmem := readCollar_collarPoint_mem hσ hk hq (codim_le_of_get hτ hget)
    have hdrop : dropPoint (placePoint k u) = u :=
      Prod.ext (Prod.ext (coordPart_placeCoord k _) rfl) rfl
    have hp : placePoint k u ∈ shadowPart τ β :=
      mem_shadowPart_iff.2 (Or.inl ⟨isStandIn_placeCoord hk.le _, by rwa [hdrop]⟩)
    refine ⟨placePoint k u, hp, ?_, ?_⟩
    · refine (shadowFamily_value_eq hk hX hσ hτ hodd (Or.inl ⟨isStandIn_placeCoord hk.le _, q, _,
        hq, hget, ?_, rfl⟩)).trans (shadowClass_mk _ _ r)
      rw [hdrop, hu, shadowPoint_readCollar_collarPoint]
    · show u = ((fold (k + 1 - k) (coordPart n (placeCoord n k u.1.1)), u.1.2), u.2)
      rw [coordPart_placeCoord, Nat.add_sub_cancel_left]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      rw [hu, readCollar_collarPoint]
      exact funext fun r ↦ by simp only [fold]; split_ifs <;> simp

/-- **The lifts on the wall** are the deepest stratum read back. -/
theorem mem_liftStrata_shadowFamily_top
    {z : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)} :
    (z ∈ liftStrata (shadowFamily hk hX hσ hτ hodd) β ∧ Excision.codim z.2.1 = k + 1) ↔
      ∃ (q : τ.family.total) (r : StratumRep X (Fin.last k).succ), q.1 ∈ τ.family.part β ∧
        value (forgetCollar τ) q = mkValue (Fin.last k).succ r ∧
        z = (readCollar k (dropPoint q.1),
          ((shadowLabel n (Fin.last k).succ k.le_succ, backFrame k r.vec), r.frame)) := by
  constructor
  · rintro ⟨⟨p, hp, hv, he⟩, hc⟩
    have hp' : p ∈ shadowPart τ β := hp
    obtain ⟨v, hv'⟩ := exists_isShadowValue hσ hτ hp'
    rw [shadowFamily_value_eq hk hX hσ hτ hodd hv'] at hv
    rcases hv' with ⟨-, -, c, -, -, -, rfl⟩ | ⟨hs, hd, c, hval, rfl⟩
    · obtain ⟨r₀, rfl⟩ := Quotient.exists_rep c
      rw [shadowClass_mk] at hv
      have h := codim_eq_of_classMk_eq hv
      rw [hc] at h
      exact absurd h (show (k : ℕ) ≠ k + 1 by omega)
    · obtain ⟨r₀, rfl⟩ := Quotient.exists_rep c
      obtain ⟨r, hr, h₁, h₂⟩ := exists_of_shadowClass_eq hv
      refine ⟨⟨placePoint (k + 1) (moveWall k (dropPoint p)), τ.family.mem_total_of_mem_part hd⟩,
        r, hd, hval.trans (congrArg (Sigma.mk (Fin.last k).succ) hr.symm),
        Prod.ext (he.trans ?_) (Prod.ext h₁ h₂)⟩
      rcases mem_shadowPart_iff.1 hp' with ⟨hs', -⟩ | ⟨-, hu, -⟩
      · exact absurd hs (not_isStandIn_succ hs')
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      show foldedCoord p.1.1 z.2.1 =
        collarBack k (coordPart n (placeCoord n (k + 1) (collarMove k (coordPart n p.1.1))))
      rw [coordPart_placeCoord, collarBack_collarMove (v := coordPart n p.1.1) fun r hr ↦
        hu r (notMem_stratumCoords_top hr), foldedCoord, hc, Nat.sub_self]
      rfl
  · rintro ⟨q, r, hq, hval, rfl⟩
    refine ⟨?_, rfl⟩
    have hcod : Structured.Excision.codim (value (forgetCollar τ) q) = k + 1 := by rw [hval]; rfl
    obtain ⟨hd, hdv⟩ := (hσ β).place_dropPoint hk hq hcod
    set u := readCollar k (dropPoint q.1)
    have hmove : moveWall k u = dropPoint q.1 :=
      Prod.ext (Prod.ext (collarMove_collarBack_of_support fun r hr ↦
        doublePart_top_eq_zero hσ hodd hd (Or.inl fun h ↦ hr (mem_insert_of_mem _ h))) rfl) rfl
    have hu : u ∈ wallBack k (doublePart (forgetCollar τ) β (k + 1)) := by
      refine ⟨fun r hr ↦ collarBack_eq_zero_of_compressed
        (fun p hp ↦ doublePart_top_eq_zero hσ hodd hd hp) hr, ?_⟩
      show moveWall k u ∈ _
      rwa [hmove]
    have hdrop : dropPoint (placePoint (k + 1) u) = u :=
      Prod.ext (Prod.ext (coordPart_placeCoord _ _) rfl) rfl
    have hs := isStandIn_placeCoord (Nat.succ_le_of_lt hk) u.1.1
    have hd' : moveWall k (dropPoint (placePoint (k + 1) u)) ∈
        doublePart (forgetCollar τ) β (k + 1) := by rwa [hdrop, hmove]
    have hval' : ∀ x (hx : x ∈ doublePart (forgetCollar τ) β (k + 1)), x = dropPoint q.1 →
        doubleValue (forgetCollar τ) (k + 1) ⟨x, τ.family.mem_total_of_mem_part hx⟩ =
          ⟨(Fin.last k).succ, Quotient.mk _ r⟩ := by
      rintro x hx rfl
      exact hdv.trans hval
    have hp : placePoint (k + 1) u ∈ shadowPart τ β :=
      mem_shadowPart_iff.2 (Or.inr ⟨hs, by rwa [hdrop]⟩)
    have hv : IsShadowValue τ β (placePoint (k + 1) u)
        (shadowClass (Fin.last k).succ k.le_succ (Quotient.mk _ r)) :=
      Or.inr ⟨hs, hd', Quotient.mk _ r, hval' _ hd' (by rw [hdrop, hmove]), rfl⟩
    refine ⟨placePoint (k + 1) u, hp,
      (shadowFamily_value_eq hk hX hσ hτ hodd hv).trans (shadowClass_mk _ _ r), ?_⟩
    show u = ((fold (k + 1 - (k + 1)) (coordPart n (placeCoord n (k + 1) u.1.1)), u.1.2), u.2)
    rw [coordPart_placeCoord, Nat.sub_self]
    rfl

/-- **The family of classes under a collar family is its shadow.** -/
theorem isShadow_shadowFamily : IsShadow (shadowFamily hk hX hσ hτ hodd) τ := by
  refine ⟨rfl, fun β ↦ Set.ext fun z ↦ ⟨?_, ?_⟩, fun β ↦ Set.ext fun z ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨zS, hS, hc, h₁, h₂⟩
    obtain ⟨q, r, hq, hval, rfl⟩ :=
      (mem_liftStrata_shadowFamily_top hk hX hσ hτ hodd).1 ⟨hS, hc⟩
    refine ⟨r, ?_, q.1, hq, ?_⟩
    · rw [h₂]
      exact Prod.ext (moveFrame_backFrame fun d p hp ↦ vec_top_eq_zero hσ hodd hk hq hval d
        (Or.inl fun h ↦ hp (mem_insert_of_mem _ h))).symm rfl
    · have hcod : Structured.Excision.codim (value (forgetCollar τ) q) = k + 1 := by
        rw [hval]; rfl
      obtain ⟨hd, -⟩ := (hσ β).place_dropPoint hk hq hcod
      refine Prod.ext (h₁.trans ?_) hval.symm
      show _ = (((Structured.Excision.foldedCoord q.1.1.1 (value (forgetCollar τ) q), q.1.1.2),
        q.1.2) : Point n a.len)
      rw [foldedCoord_eq_coordPart hcod]
      exact Prod.ext (Prod.ext (collarMove_collarBack_of_support fun p hp ↦
        doublePart_top_eq_zero hσ hodd hd (Or.inl fun h ↦ hp (mem_insert_of_mem _ h))) rfl) rfl
  · rintro ⟨r, hr, q, hq, he⟩
    obtain ⟨hz, hval⟩ := Prod.mk.inj he
    obtain ⟨hS, hc⟩ := (mem_liftStrata_shadowFamily_top hk hX hσ hτ hodd (β := β)).2
      ⟨⟨q, τ.family.mem_total_of_mem_part hq⟩, r, hq, hval.symm, rfl⟩
    refine ⟨_, hS, hc, ?_, ?_⟩
    · have hcod : Structured.Excision.codim (value (forgetCollar τ)
          ⟨q, τ.family.mem_total_of_mem_part hq⟩) = k + 1 := by rw [← hval]; rfl
      obtain ⟨hd, -⟩ := (hσ β).place_dropPoint hk hq hcod
      refine hz.trans ?_
      rw [foldedCoord_eq_coordPart hcod]
      exact Prod.ext (Prod.ext (collarMove_collarBack_of_support fun p hp ↦
        doublePart_top_eq_zero hσ hodd hd (Or.inl fun h ↦ hp (mem_insert_of_mem _ h))).symm rfl) rfl
    · rw [← hr]
      exact Prod.ext (moveFrame_backFrame fun d p hp ↦ vec_top_eq_zero hσ hodd hk
        (q := ⟨q, τ.family.mem_total_of_mem_part hq⟩) hq hval.symm d
        (Or.inl fun h ↦ hp (mem_insert_of_mem _ h))).symm rfl
  · rintro ⟨zS, hS, hc, h₁, h₂⟩
    obtain ⟨q, r, hq, hget, rfl⟩ :=
      (mem_liftStrata_shadowFamily_lower hk hX hσ hτ hodd).1 ⟨hS, hc⟩
    refine ⟨q.1, hq, r, hget, ?_, ?_⟩
    · rw [h₂]
      exact Prod.ext (moveFrame_backFrame fun d p hp ↦ vec_support_of_get hτ hget d hp).symm rfl
    · refine Eq.trans ?_ h₁.symm
      exact Prod.ext (Prod.ext (collarMove_collarBack_of_support fun p hp ↦
        indicator_of_notMem hp _).symm rfl) rfl
  · rintro ⟨q, hq, r, hget, hr, hz⟩
    obtain ⟨hS, hc⟩ := (mem_liftStrata_shadowFamily_lower hk hX hσ hτ hodd (β := β)).2
      ⟨⟨q, τ.family.mem_total_of_mem_part hq⟩, r, hq, hget, rfl⟩
    refine ⟨_, hS, hc, ?_, ?_⟩
    · rw [← hz]
      exact Prod.ext (Prod.ext (collarMove_collarBack_of_support fun p hp ↦
        indicator_of_notMem hp _).symm rfl) rfl
    · rw [← hr]
      exact Prod.ext (moveFrame_backFrame fun d p hp ↦ vec_support_of_get hτ hget d hp).symm rfl

end CobordismSingularities.Collar
