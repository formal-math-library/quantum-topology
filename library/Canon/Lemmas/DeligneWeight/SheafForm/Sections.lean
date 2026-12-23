/-
The sections of Godement's resolution as a complex with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Fine
import Canon.Lemmas.DeligneWeight.Comparison.Germs
import Canon.Lemmas.DeligneWeight.Comparison.Truncation
import Canon.Lemmas.DeligneWeight.Godement.Comparison
import Canon.Lemmas.DeligneWeight.SheafForm.Germs

/-!
# Derived sections as a complex with local conditions

Let `A` be a complex of presheaves on a space `X`.  The global sections of the Godement resolutions
of its terms form a double complex, the complex `RΓ(X, A)`.  The canonical truncations of `A` are
conditions on the germs of a section, so this is a complex with local conditions on `X`, and it is
fine.  If each germ of each term of `A` is that of a global section, then near each point the
complex of the global sections of `A` is quasi-isomorphic to it, with all the truncations.

## Main definitions

* `FurtherNotions.DeligneWeight.derivedSections d hd c`: the complex `RΓ(X, A)` with the truncations
  `τ≤(c m) A` as local conditions.
* `FurtherNotions.DeligneWeight.globalSections d hd c`: the complex of the global sections of `A`.
* `FurtherNotions.DeligneWeight.toDerivedSections`: the map from the latter to the former.

## Main results

* `FurtherNotions.DeligneWeight.isFine_derivedSections`
* `FurtherNotions.DeligneWeight.isLocalQuasiIso_toDerivedSections`
-/

open ComparisonTheorems.DeligneWeight CategoryTheory Opposite Set TopologicalSpace Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {X : TopCat.{0}} {A : ℕ → RationalPresheaf X} {d : ∀ q, A q ⟶ A (q + 1)}

variable (d) in
/-- The coboundary of the coefficients, as a map of the double complex. -/
def innerSum (v : DerivedSections A) : DerivedSections A
  | _, 0 => 0
  | b, q + 1 => DerivedSections.coefficientCoboundary d b q (v b q)

/-- The coboundary of Godement's resolutions, as a map of the double complex. -/
def outerSum (v : DerivedSections A) : DerivedSections A
  | 0, _ => 0
  | b + 1, q => (godementCoboundary (A q) (b + 1)).app (op ⊤) (v b q)

theorem coboundary_apply (v : DerivedSections A) (b q : ℕ) :
    DerivedSections.coboundary d v b q = innerSum d v b q + (-1 : ℚ) ^ q • outerSum v b q := by
  cases b <;> cases q <;> rfl

/-- The coboundary of the total complex squares to zero. -/
theorem coboundary_coboundary (hd : ∀ q, d q ≫ d (q + 1) = 0) (v : DerivedSections A) :
    DerivedSections.coboundary d (DerivedSections.coboundary d v) = 0 := by
  rw [← sectionsD_top, ← sectionsD_top]
  exact totalD_totalD rowD_rowD (columnD_columnD hd) rowD_columnD v

variable (d) in
/-- The complex `RΓ(X, A)` of a complex `A` of presheaves as a **complex with local conditions**:
over a set `V` the step `m` of the filtration consists of the sections whose germs at the points of
`V` belong to the canonical truncation `τ≤(c m) A`. -/
abbrev derivedSections (hd : ∀ q, d q ≫ d (q + 1) = 0) (c : ℤ →o WithTop ℤ) : LocalComplex X where
  A := DerivedSections A
  d := (DerivedSections.coboundary d).toAddMonoidHom
  P V n m :=
    { carrier := {v | ∀ b q : ℕ, ((b : ℤ) + q ≠ n → v b q = 0) ∧
        ∀ x ∈ V, germAt _ x (v b q) ∈ stalkTruncation d (c m) (b + 1) q x}
      zero_mem' b q := ⟨fun _ => rfl, fun x _ => by simp [zero_mem]⟩
      add_mem' hv hw b q := ⟨fun h => by simp [(hv b q).1 h, (hw b q).1 h],
        fun x hx => by simpa using add_mem ((hv b q).2 x hx) ((hw b q).2 x hx)⟩
      neg_mem' hv b q := ⟨fun h => by simp [(hv b q).1 h],
        fun x hx => by simpa using neg_mem ((hv b q).2 x hx)⟩ }
  d_d := coboundary_coboundary hd
  anti h _ _ _ hv b q := ⟨(hv b q).1, fun x hx => (hv b q).2 x (h hx)⟩
  mono h _ hv b q :=
    ⟨(hv b q).1, fun x hx => stalkTruncation_mono (c.monotone h) ((hv b q).2 x hx)⟩
  d_mem {V n m v} hv b q := by
    change (_ → DerivedSections.coboundary d v b q = 0) ∧
      ∀ x ∈ V, germAt _ x (DerivedSections.coboundary d v b q) ∈ _
    rw [coboundary_apply]
    refine ⟨fun h => ?_, fun x hx => ?_⟩
    · have h1 : innerSum d v b q = 0 := by
        rcases q with _ | q
        · rfl
        · exact (congrArg _ ((hv b q).1 (by omega))).trans (map_zero _)
      have h2 : outerSum v b q = 0 := by
        rcases b with _ | b
        · rfl
        · exact (congrArg _ ((hv b q).1 (by omega))).trans (map_zero _)
      rw [h1, h2, smul_zero, add_zero]
    · rw [map_add, map_smul]
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · rcases q with _ | q
        · simp [innerSum, zero_mem]
        · exact (germAt_app _ _).symm ▸ stalkMap_godementMap_mem hd ((hv b q).2 x hx)
      · rcases b with _ | b
        · simp [outerSum, zero_mem]
        · exact (germAt_app _ _).symm ▸ stalkMap_godementCoboundary_mem ((hv b q).2 x hx)
  mem_empty hv _ b q := ⟨(hv b q).1, fun _ hx => hx.elim⟩

variable (hd : ∀ q, d q ≫ d (q + 1) = 0) (c : ℤ →o WithTop ℤ) {n m : ℤ} {x : X}

/-- The derived sections are fine: discontinuous sections can be glued from any sections given for
the points. -/
theorem isFine_derivedSections : (derivedSections d hd c).IsFine := by
  refine fun N hN => ⟨⟨⟨fun a b q y => valueAt (godement (A q) b) y.1 (a y.1 b q), rfl⟩,
    fun _ _ => rfl⟩, fun _ => rfl, fun V hV n m a ha b q => ⟨fun h => funext fun y =>
      congrFun ((ha y.1 b q).1 h) y, fun x hx => germAt_mem_stalkTruncation_iff.2 ?_⟩⟩
  filter_upwards [hV.mem_nhds hx] with y hy
  exact (germAt_mem_stalkTruncation_iff.1
    ((ha y b q).2 y ⟨hy, mem_of_mem_nhds (hN y)⟩)).self_of_nhds

theorem isBoundedBelow_derivedSections : (derivedSections d hd c).IsBoundedBelow := fun m =>
  ⟨0, fun _ _ _ _ hv b q => ⟨(hv b q).1, fun _ _ => by
    rw [(hv b q).1 (by omega)]
    simp [zero_mem]⟩⟩

variable (d) in
/-- The coboundary of a complex of presheaves on families of global sections. -/
def sectionsCoboundary : (∀ q, (A q).obj (op ⊤)) →ₗ[ℚ] ∀ q, (A q).obj (op ⊤) :=
  LinearMap.pi fun q => match q with
    | 0 => 0
    | q + 1 => ((d q).app (op ⊤)).hom ∘ₗ LinearMap.proj q

variable (d) in
/-- The **complex of the global sections** of a complex `A` of presheaves: over a set `V` the step
`m` of the filtration consists of the sections whose germs at the points of `V` belong to the
canonical truncation `τ≤(c m) A`. -/
abbrev globalSections : LocalComplex X where
  A := ∀ q, (A q).obj (op ⊤)
  d := (sectionsCoboundary d).toAddMonoidHom
  P V n m :=
    { carrier := {a | ∀ q : ℕ, ((q : ℤ) ≠ n → a q = 0) ∧
        ∀ x ∈ V, germAt (A q) x (a q) ∈ stalkTruncation d (c m) 0 q x}
      zero_mem' q := ⟨fun _ => rfl, fun x _ => by simp [zero_mem]⟩
      add_mem' ha ha' q := ⟨fun h => by simp [(ha q).1 h, (ha' q).1 h],
        fun x hx => by simpa using add_mem ((ha q).2 x hx) ((ha' q).2 x hx)⟩
      neg_mem' ha q := ⟨fun h => by simp [(ha q).1 h],
        fun x hx => by simpa using neg_mem ((ha q).2 x hx)⟩ }
  d_d a := by
    funext q
    rcases q with _ | _ | q
    · rfl
    · exact map_zero ((d 0).app (op ⊤)).hom
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hd q) (op ⊤)) (a q)
  anti h _ _ _ ha q := ⟨(ha q).1, fun x hx => (ha q).2 x (h hx)⟩
  mono h _ ha q := ⟨(ha q).1, fun x hx => stalkTruncation_mono (c.monotone h) ((ha q).2 x hx)⟩
  d_mem {V n m a} ha q := by
    rcases q with _ | q
    · exact ⟨fun _ => rfl, fun x _ => (map_zero (germAt (A 0) x)).symm ▸ zero_mem _⟩
    · exact ⟨fun h => (congrArg ((d q).app (op ⊤)).hom ((ha q).1 (by omega))).trans (map_zero _),
        fun x hx => (germAt_app _ _).symm ▸ stalkMap_godementMap_mem hd ((ha q).2 x hx)⟩
  mem_empty ha _ q := ⟨(ha q).1, fun _ hx => hx.elim⟩

/-- The map from the global sections to the derived sections. -/
def toDerivedSections : (globalSections d hd c).Hom (derivedSections d hd c) where
  f :=
    { toFun a := Pi.single 0 fun q => (toDiscontinuous (A q)).app (op ⊤) (a q)
      map_zero' := by
        funext b q
        rcases b with _ | b
        · exact map_zero ((toDiscontinuous (A q)).app (op ⊤)).hom
        · rfl
      map_add' a a' := by
        funext b q
        rcases b with _ | b
        · exact map_add ((toDiscontinuous (A q)).app (op ⊤)).hom _ _
        · exact (add_zero (0 : (godement (A q) (b + 2)).obj (op ⊤))).symm }
  f_d a := by
    let v : DerivedSections A := Pi.single 0 fun q => (toDiscontinuous (A q)).app (op ⊤) (a q)
    change Pi.single 0 (fun q => (toDiscontinuous (A q)).app (op ⊤) (sectionsCoboundary d a q)) =
      DerivedSections.coboundary d v
    funext b q
    rw [coboundary_apply]
    rcases b with _ | b
    · rw [outerSum, smul_zero, add_zero, Pi.single_eq_same]
      rcases q with _ | q
      · exact map_zero ((toDiscontinuous (A 0)).app (op ⊤)).hom
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (comp_toDiscontinuous (d q)) (op ⊤))
          (a q)
    · have h1 : innerSum d v (b + 1) q = 0 := by
        rcases q with _ | q
        · rfl
        · exact map_zero _
      have h2 : outerSum v (b + 1) q = 0 := by
        rcases b with _ | b
        · exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (godementCoboundary_comp (A q) 0) (op ⊤)) (a q)
        · exact map_zero ((godementCoboundary (A q) (b + 2)).app (op ⊤)).hom
      rw [h1, h2, smul_zero, add_zero]
      rfl
  f_mem {V n m a} ha b q := by
    rcases b with _ | b
    · refine ⟨fun h => (congrArg ((toDiscontinuous (A q)).app (op ⊤)).hom
        ((ha q).1 (by omega))).trans (map_zero _), fun x hx => ?_⟩
      have h := stalkMap_godementCoboundary_mem ((ha q).2 x hx)
      rwa [← germAt_app] at h
    · exact ⟨fun _ => rfl, fun x _ => (map_zero (germAt (godement (A q) (b + 2)) x)).symm ▸
        zero_mem _⟩

variable {c}

/-- A section of Godement's resolutions belongs to a step near a point if its germs there do. -/
theorem mem_germComplex_derivedSections {v : DerivedSections A} :
    v ∈ ((derivedSections d hd c).germComplex x).weight n m ↔
      ∀ b q : ℕ, ((b : ℤ) + q ≠ n → v b q = 0) ∧
        germAt _ x (v b q) ∈ stalkTruncation d (c m) (b + 1) q x := by
  refine ⟨fun ⟨N, hN, hv⟩ b q => ⟨(hv b q).1, (hv b q).2 x (mem_of_mem_nhds hN)⟩, fun hv => ?_⟩
  refine ⟨{y | ∀ b ∈ Finset.range (n.toNat + 1), germAt _ y (v b (n.toNat - b)) ∈
    stalkTruncation d (c m) (b + 1) (n.toNat - b) y}, (Filter.eventually_all_finset _).2 fun b _ =>
      eventually_germAt_mem (hv b _).2, fun b q => ⟨(hv b q).1, fun y hy => ?_⟩⟩
  by_cases h : (b : ℤ) + q = n
  · obtain rfl : q = n.toNat - b := by omega
    exact hy b (Finset.mem_range.2 (by omega))
  · rw [(hv b q).1 h, map_zero]
    exact zero_mem _

/-- A global section belongs to a step near a point if its germ there does. -/
theorem mem_germComplex_globalSections {a : ∀ q, (A q).obj (op ⊤)} :
    a ∈ ((globalSections d hd c).germComplex x).weight n m ↔
      ∀ q : ℕ, ((q : ℤ) ≠ n → a q = 0) ∧ germAt (A q) x (a q) ∈ stalkTruncation d (c m) 0 q x := by
  refine ⟨fun ⟨N, hN, ha⟩ q => ⟨(ha q).1, (ha q).2 x (mem_of_mem_nhds hN)⟩, fun ha =>
    ⟨{y | germAt _ y (a n.toNat) ∈ stalkTruncation d (c m) 0 n.toNat y},
      eventually_germAt_mem (ha _).2, fun q => ⟨(ha q).1, fun y hy => ?_⟩⟩⟩
  by_cases h : (q : ℤ) = n
  · obtain rfl : q = n.toNat := by omega
    exact hy
  · rw [(ha q).1 h, map_zero]
    exact zero_mem _

/-- **Derived sections near a point.**  If each germ of the terms of the complex `A` is that of a
global section, then the global sections of `A` are locally quasi-isomorphic to `RΓ(X, A)`, with the
canonical truncations. -/
theorem isLocalQuasiIso_toDerivedSections (hA : ∀ q x, Function.Surjective (germAt (A q) x))
    (m : ℤ) : (toDerivedSections hd c).IsLocalQuasiIso m := by
  refine LocalComplex.Hom.isLocalQuasiIso_iff.2 fun x =>
    FilteredComplex.Hom.bijectiveBetween_iff.2 fun n a v ha hv hdv => ?_
  have ha := (mem_germComplex_globalSections hd).1 ha.1
  have hv := (mem_germComplex_derivedSections hd).1 hv
  have hdv := (mem_germComplex_derivedSections hd).1 hdv
  let φ := (toDerivedSections hd c).f
  let D := DerivedSections.coboundary d
  have hsurj (b q : ℕ) : Function.Surjective (germAt (godement (A q) b) x) := by
    rcases b with _ | b
    · exact hA q x
    · exact surjective_germAt_discontinuous
  have hlift (b q : ℕ) : ∃ t, germAt (godement (A q) b) x t = valueAt (godement (A q) b) x (v b q) ∧
      (v b q = 0 → t = 0) := by
    by_cases h : v b q = 0
    · exact ⟨0, by rw [h, map_zero, map_zero], fun _ => rfl⟩
    · obtain ⟨t, ht⟩ := hsurj b q (valueAt (godement (A q) b) x (v b q))
      exact ⟨t, ht, fun h' => (h h').elim⟩
  choose k hk hk0 using hlift
  let u : DerivedSections A := fun b q => (-1 : ℚ) ^ q • k (b + 1) q
  have hu (b q : ℕ) : germAt _ x (u b q) = (-1 : ℚ) ^ q • valueAt _ x (v (b + 1) q) := by
    rw [map_smul, hk]
  have hsign (q : ℕ) : (-1 : ℚ) ^ q * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  have hinner (b q : ℕ) : germAt (godement (A q) (b + 1)) x (innerSum d u b q) =
      -((-1 : ℚ) ^ q • valueAt (godement (A q) (b + 1)) x (innerSum d v (b + 1) q)) := by
    rcases q with _ | q
    · simp [innerSum]
    · refine (germAt_app (godementMap (d q) (b + 1)) (u b q)).trans ?_
      rw [hu, map_smul, pow_succ, mul_neg_one, neg_smul, neg_neg]
      rfl
  have hvalue (b q : ℕ) :
      germAt (godement (A q) (b + 1)) x ((godementCoboundary (A q) b).app (op ⊤) (k b q)) =
        germAt (godement (A q) (b + 1)) x (v b q) -
          valueAt (godement (A q) (b + 1)) x (outerSum v (b + 1) q) := by
    rw [germAt_app, hk]
    exact (sub_sub_cancel _ _).symm
  have hD (b q : ℕ) : germAt (godement (A q) (b + 1)) x ((φ (k 0) + D u) b q) =
      germAt (godement (A q) (b + 1)) x (v b q) -
        (-1 : ℚ) ^ q • valueAt (godement (A q) (b + 1)) x ((φ a + D v) (b + 1) q) := by
    have h1 : (φ (k 0) + D u) b q =
        innerSum d u b q + (godementCoboundary (A q) b).app (op ⊤) (k b q) := by
      rcases b with _ | b
      · change (toDiscontinuous (A q)).app (op ⊤) (k 0 q) + DerivedSections.coboundary d u 0 q = _
        rw [coboundary_apply, outerSum, smul_zero, add_zero, add_comm]
        rfl
      · change 0 + DerivedSections.coboundary d u (b + 1) q = _
        rw [zero_add, coboundary_apply, outerSum, map_smul, smul_smul, hsign, one_smul]
    have h2 : (φ a + D v) (b + 1) q =
        innerSum d v (b + 1) q + (-1 : ℚ) ^ q • outerSum v (b + 1) q :=
      (zero_add _).trans (coboundary_apply v (b + 1) q)
    rw [h1, h2, map_add, hinner, hvalue, map_add, map_smul, smul_add, smul_smul, hsign, one_smul]
    abel
  have hC (q : ℕ) : germAt (A q) x ((a + sectionsCoboundary d (k 0)) q) =
      valueAt (A q) x ((φ a + D v) 0 q) := by
    have h1 : (φ a + D v) 0 q = (toDiscontinuous (A q)).app (op ⊤) (a q) + innerSum d v 0 q := by
      change (toDiscontinuous (A q)).app (op ⊤) (a q) + DerivedSections.coboundary d v 0 q = _
      rw [coboundary_apply, outerSum, smul_zero, add_zero]
    rw [h1, Pi.add_apply, map_add, map_add]
    congr 1
    rcases q with _ | q
    · exact (map_zero _).trans (map_zero _).symm
    · exact (germAt_app (d q) (k 0 q)).trans (congrArg (stalkMap (d q) x) (hk 0 q))
  have hvx (b q : ℕ) : valueAt _ x (v b q) ∈ stalkTruncation d (c m) b q x :=
    (germAt_mem_stalkTruncation_iff.1 (hv b q).2).self_of_nhds
  have hwx (b q : ℕ) : valueAt _ x ((φ a + D v) b q) ∈ stalkTruncation d (c (m - 1)) b q x :=
    (germAt_mem_stalkTruncation_iff.1 (hdv b q).2).self_of_nhds
  have h₁ : k 0 ∈ ((globalSections d hd c).germComplex x).weight n m :=
    (mem_germComplex_globalSections hd).2 fun q =>
      ⟨fun hq => hk0 0 q ((hv 0 q).1 (by simpa using hq)), hk 0 q ▸ hvx 0 q⟩
  have h₂ : u ∈ ((derivedSections d hd c).germComplex x).weight (n - 1) m :=
    (mem_germComplex_derivedSections hd).2 fun b q =>
      ⟨fun hq => (congrArg ((-1 : ℚ) ^ q • ·) (hk0 (b + 1) q ((hv (b + 1) q).1
        (by push_cast; omega)))).trans (smul_zero _),
        hu b q ▸ Submodule.smul_mem _ _ (hvx (b + 1) q)⟩
  have h₃ := (mem_germComplex_globalSections hd).1
    (((globalSections d hd c).germComplex x).d_mem h₁)
  have h₄ := (mem_germComplex_derivedSections hd).1
    (add_mem (((toDerivedSections hd c).germHom x).map_mem h₁)
      (sub_add_cancel n 1 ▸ ((derivedSections d hd c).germComplex x).d_mem h₂))
  refine ⟨k 0, h₁, u, h₂, (mem_germComplex_globalSections hd).2 fun q => ⟨fun hq => ?_, ?_⟩,
    (mem_germComplex_derivedSections hd).2 fun b q => ⟨fun hq => ?_, ?_⟩⟩
  · exact (congrArg₂ (· + ·) ((ha q).1 hq) ((h₃ q).1 hq)).trans (add_zero 0)
  · exact hC q ▸ hwx 0 q
  · exact (congrArg₂ (· - ·) ((hv b q).1 hq) ((h₄ b q).1 hq)).trans (sub_zero 0)
  · have h₅ := (map_sub (germAt _ x) (v b q) ((φ (k 0) + D u) b q)).trans
      ((congrArg _ (hD b q)).trans (sub_sub_cancel _ _))
    exact h₅ ▸ Submodule.smul_mem _ _ (hwx (b + 1) q)

/-! ### The canonical truncations -/

/-- The steps of the canonical truncations. -/
def canonicalSteps : ℤ →o WithTop ℤ :=
  ⟨WithTop.some, WithTop.coe_mono⟩

/-- The filtration with two steps: from `0` on all elements, below only zero. -/
def coarseSteps : ℤ →o WithTop ℤ where
  toFun m := if 0 ≤ m then ⊤ else (-1 : ℤ)
  monotone' m m' h := by
    by_cases hm : 0 ≤ m
    · simp [hm, hm.trans h]
    · simp only [hm, if_false]
      split_ifs <;> simp

theorem stalkTruncation_coarseSteps_of_nonneg {b q : ℕ} (h : 0 ≤ m) :
    stalkTruncation d (coarseSteps m) b q x = ⊤ := by
  rw [show coarseSteps m = ⊤ from if_pos h]
  exact eq_top_iff.2 fun s _ => ⟨fun h => (not_top_lt h).elim, fun h => (WithTop.top_ne_coe h).elim⟩

theorem stalkTruncation_coarseSteps_of_neg {b q : ℕ} (h : m < 0) :
    stalkTruncation d (coarseSteps m) b q x = ⊥ := by
  rw [show coarseSteps m = (-1 : ℤ) from if_neg (by omega)]
  exact eq_bot_iff.2 fun s hs => hs.1 (WithTop.coe_lt_coe.2 (by omega))

section

variable {hd} {V : Set X} {a : ∀ q, (A q).obj (op ⊤)}

/-- The upper step of the filtration with two steps contains all sections. -/
theorem mem_globalSections_zero_iff :
    a ∈ (globalSections d hd coarseSteps).P V n 0 ↔ ∀ q : ℕ, (q : ℤ) ≠ n → a q = 0 := by
  simp [stalkTruncation_coarseSteps_of_nonneg]

/-- The lower step of the filtration with two steps contains the sections that are zero near the
points. -/
theorem mem_globalSections_neg_one_iff : a ∈ (globalSections d hd coarseSteps).P V n (-1) ↔
    ∀ q : ℕ, ((q : ℤ) ≠ n → a q = 0) ∧ ∀ x ∈ V, germAt (A q) x (a q) = 0 := by
  simp [stalkTruncation_coarseSteps_of_neg]

end

/-- The canonical truncations of the complex of the global sections with two steps are the complex
of the global sections with all steps. -/
theorem mem_truncate_globalSections_iff {V : Set X} {a : ∀ q, (A q).obj (op ⊤)} :
    a ∈ (globalSections d hd coarseSteps).truncate.P V n m ↔
      a ∈ (globalSections d hd canonicalSteps).P V n m := by
  rw [LocalComplex.mem_truncate, mem_globalSections_zero_iff, mem_globalSections_neg_one_iff,
    mem_globalSections_neg_one_iff]
  refine ⟨fun ⟨ha, hv, hc⟩ q => ⟨ha q, fun x hx => ?_⟩, fun ha => ⟨fun q => (ha q).1,
    fun h q => ⟨(ha q).1, fun x hx => ?_⟩, fun h q => ⟨?_, fun x hx => ?_⟩⟩⟩
  · by_cases hq : (q : ℤ) = n
    · exact ⟨fun h => (hv (hq ▸ WithTop.coe_lt_coe.1 h) q).2 x hx, fun h =>
        (germAt_app _ _).symm.trans ((hc (hq ▸ (WithTop.coe_eq_coe.1 h).le) (q + 1)).2 x hx)⟩
    · rw [ha q hq, map_zero]
      exact zero_mem _
  · by_cases hq : (q : ℤ) = n
    · exact ((ha q).2 x hx).1 (WithTop.coe_lt_coe.2 (hq ▸ h))
    · rw [(ha q).1 hq, map_zero]
  · exact ((globalSections d hd canonicalSteps).d_mem ha q).1
  · rcases q with _ | q
    · exact map_zero _
    · refine (germAt_app _ _).trans ?_
      change stalkMap (d q) x (germAt (A q) x (a q)) = 0
      by_cases hq : (q : ℤ) = n
      · rcases h.lt_or_eq with h | h
        · rw [((ha q).2 x hx).1 (WithTop.coe_lt_coe.2 (hq ▸ h)), map_zero]
        · exact ((ha q).2 x hx).2 (congrArg _ (h.trans hq.symm))
      · rw [(ha q).1 hq, map_zero, map_zero]

/-- The map from the canonical truncations of the complex of the global sections to the derived
sections. -/
def toDerivedTruncation :
    (globalSections d hd coarseSteps).truncate.Hom (derivedSections d hd canonicalSteps) where
  f := (toDerivedSections hd canonicalSteps).f
  f_d := (toDerivedSections hd canonicalSteps).f_d
  f_mem ha :=
    (toDerivedSections hd canonicalSteps).f_mem ((mem_truncate_globalSections_iff hd).1 ha)

/-- If each germ of the terms of `A` is that of a global section, then the canonical truncations of
the complex of the global sections are locally quasi-isomorphic to those of `RΓ(X, A)`. -/
theorem isLocalQuasiIso_toDerivedTruncation (hA : ∀ q x, Function.Surjective (germAt (A q) x))
    (m : ℤ) : (toDerivedTruncation hd).IsLocalQuasiIso m := by
  intro x N hN n a ha hda
  obtain ⟨N', hN', e, he, hae⟩ := isLocalQuasiIso_toDerivedSections hd (c := canonicalSteps) hA m
    x N hN n a ⟨(mem_truncate_globalSections_iff hd).1 ha.1, ha.2⟩
      ⟨(mem_truncate_globalSections_iff hd).1 hda.1, hda.2⟩
  exact ⟨N', hN', e, ⟨(mem_truncate_globalSections_iff hd).2 he.1, he.2⟩,
    (mem_truncate_globalSections_iff hd).2 hae.1, hae.2⟩

/-- Over the whole space the conditions are those of the truncations of the complex `RΓ(X, A)`. -/
theorem mem_derivedSections_univ_iff {v : DerivedSections A} :
    v ∈ (derivedSections d hd canonicalSteps).P univ n m ↔
      (∀ b q : ℕ, (b : ℤ) + q ≠ n → v b q = 0) ∧ ∀ b q : ℕ, (m < q → v b q = 0) ∧
        (m = q → DerivedSections.coefficientCoboundary d b q (v b q) = 0) := by
  refine ⟨fun hv => ⟨fun b q => (hv b q).1, fun b q => ?_⟩, fun hv b q => ⟨hv.1 b q, fun x _ =>
    ⟨fun h => by rw [(hv.2 b q).1 (WithTop.coe_lt_coe.1 h), map_zero], fun h => ?_⟩⟩⟩
  · have h1 (y : X) := (germAt_mem_stalkTruncation_iff.1 ((hv b q).2 y trivial)).self_of_nhds
    exact ⟨fun h => funext fun y => (h1 y.1).1 (WithTop.coe_lt_coe.2 h),
      fun h => funext fun y => (h1 y.1).2 (congrArg _ h)⟩
  · rw [← germAt_app]
    exact (congrArg _ ((hv.2 b q).2 (WithTop.coe_eq_coe.1 h))).trans (map_zero _)

end FurtherNotions.DeligneWeight

end
