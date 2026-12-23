import Canon.Lemmas.Algebra.SimplicialModules.Cone
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelHom

/-!
# Total quasi-isomorphisms and totalizations

The graded chains of the total complex at a position are the elements of the totalization of the
simplicial module there with all components of one total degree.  So a map of tuples is a total
quasi-isomorphism exactly when its maps of simplicial modules are bijective on the homology of
the totalizations.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.totalPart`, `toTotal`.
* `DerivedGeometry.SimplicialModuleTuple.isTotalEquiv_homAt_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul DirectSum
  SimplicialDifferential

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {X Y : SimplicialModuleTuple k}
  {a : Fin (X.obj.obj (op ⦋0⦌)).index.card} {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card}

/-- The totalization of the simplicial module at a position. -/
abbrev Totalization (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) : Type u :=
  ⨁ p : ℕ, (X.moduleAt a).obj (op ⦋p⦌)

/-- The part of total degree `n`. -/
noncomputable def totalPart (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) (n : ℤ) :
    X.Totalization a →+ X.Totalization a :=
  DirectSum.map fun p => (X.levelModule a p).component (n - p)

theorem totalPart_apply (n : ℤ) (x : X.Totalization a) (p : ℕ) :
    totalPart X a n x p = (X.levelModule a p).component (n - p) (x p) := by
  rfl

/-- The total differential lowers the total degree by one. -/
theorem totalPart_totalMap (n : ℤ) (x : X.Totalization a) :
    totalPart X a n (totalMap (X.moduleAt a) (X.differentialAt a) x) =
      totalMap (X.moduleAt a) (X.differentialAt a) (totalPart X a (n + 1) x) := by
  refine DFinsupp.ext fun p => ?_
  have hd : ∀ u : (X.levelModule a p).carrier,
      (X.levelModule a p).component (n - p) ((X.levelModule a p).d u) =
        (X.levelModule a p).d ((X.levelModule a p).component (n + 1 - p) u) := fun u => by
    induction u using DGModule.induction_on with
    | h₀ => simp
    | hadd u v hu hv => simp [hu, hv]
    | hmem i u hu =>
      rcases eq_or_ne i (n + 1 - p) with rfl | hi
      · rw [DGModule.component_of_mem hu, DGModule.component_of_mem]
        rw [show n - p = n + 1 - p - 1 by ring]
        exact (X.levelModule a p).d_mem hu
      · rw [DGModule.component_of_mem_ne hu hi, map_zero, DGModule.component_of_mem_ne
          ((X.levelModule a p).d_mem hu) (by omega)]
  let L (i : Fin (p + 2)) : (X.levelModule a (p + 1)).carrier →+ (X.levelModule a p).carrier :=
    X.levelMap a (SimplexCategory.δ i).op
  have hL : ∀ (i : Fin (p + 2)) {j : ℤ} {u : (X.levelModule a (p + 1)).carrier},
      u ∈ (X.levelModule a (p + 1)).deg j → L i u ∈ (X.levelModule a p).deg j :=
    fun i _ _ hu => X.levelMap_mem a _ hu
  have hf : ∀ (i : Fin (p + 2)) (u : (X.levelModule a (p + 1)).carrier),
      (X.levelModule a p).component (n - p) (L i u) =
        L i ((X.levelModule a (p + 1)).component (n + 1 - (p + 1 : ℕ)) u) := fun i u => by
    induction u using DGModule.induction_on with
    | h₀ => simp
    | hadd u v hu hv => simp [hu, hv]
    | hmem j u hu =>
      rcases eq_or_ne j (n + 1 - (p + 1 : ℕ)) with rfl | hj
      · rw [DGModule.component_of_mem hu, DGModule.component_of_mem]
        rw [show n - p = n + 1 - (p + 1 : ℕ) by push_cast; ring]
        exact hL i hu
      · rw [DGModule.component_of_mem_ne hu hj, map_zero, DGModule.component_of_mem_ne
          (hL i hu) (by push_cast at hj ⊢; omega)]
  let c : (X.levelModule a p).carrier →+ (X.levelModule a p).carrier :=
    (X.levelModule a p).component (n - p)
  rw [totalPart_apply, totalMap_apply, totalMap_apply, faceSum_apply, faceSum_apply,
    totalPart_apply, totalPart_apply]
  refine (map_add c _ _).trans (congrArg₂ (· + ·) ((map_zsmul c _ _).trans (congrArg _ (hd _))) ?_)
  exact (map_sum c _ _).trans (Finset.sum_congr rfl fun i _ =>
    (map_zsmul c _ _).trans (congrArg _ (hf i _)))

/-- An element of the totalization is the sum of its parts in finitely many degrees. -/
theorem exists_sum_totalPart (x : X.Totalization a) :
    ∃ s : Finset ℤ, x = ∑ n ∈ s, totalPart X a n x := by
  classical
  have key : ∀ (z : X.Totalization a) (s : Finset ℤ), z = ∑ n ∈ s, totalPart X a n z →
      ∀ n ∉ s, totalPart X a n z = 0 := fun z s hz n hn => by
    refine DFinsupp.ext fun p => ?_
    conv_lhs => rw [hz]
    rw [map_sum, DFinsupp.finsetSum_apply, DFinsupp.zero_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [totalPart_apply, totalPart_apply]
    exact DGModule.component_of_mem_ne (DGModule.component_mem _ _ _)
      (fun e => hn (by rwa [show n = m by linarith]))
  have hadd : ∀ y z : X.Totalization a, (∃ s, y = ∑ n ∈ s, totalPart X a n y) →
      (∃ t, z = ∑ n ∈ t, totalPart X a n z) → ∃ r, y + z = ∑ n ∈ r, totalPart X a n (y + z) := by
    rintro y z ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [← Finset.sum_subset Finset.subset_union_left fun n _ hn => key y s hs n hn,
      ← Finset.sum_subset Finset.subset_union_right fun n _ hn => key z t ht n hn, ← hs, ← ht]
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, by simp⟩
  | add x y hx hy => exact hadd x y hx hy
  | of p u =>
    let ι : (X.levelModule a p).carrier →+ X.Totalization a :=
      DirectSum.of (fun p : ℕ => (X.moduleAt a).obj (op ⦋p⦌)) p
    change ∃ s : Finset ℤ, ι u = ∑ n ∈ s, totalPart X a n (ι u)
    induction (show (X.levelModule a p).carrier from u) using DGModule.induction_on with
    | h₀ => exact ⟨∅, by simp⟩
    | hadd v w hv hw =>
      rw [map_add]
      exact hadd _ _ hv hw
    | hmem j v hv =>
      refine ⟨{j + p}, DFinsupp.ext fun q => ?_⟩
      rw [Finset.sum_singleton, totalPart_apply]
      rcases eq_or_ne q p with rfl | hq
      · have e : ι v q = v := DirectSum.of_eq_same _ _
        rw [add_sub_cancel_right]
        exact e.trans ((DGModule.component_of_mem hv).symm.trans (congrArg _ e.symm))
      · have e : ι v q = 0 := DirectSum.of_eq_of_ne _ _ _ hq
        exact e.trans ((map_zero _).symm.trans (congrArg _ e.symm))

/-- A chain of one degree in the totalization. -/
noncomputable def toTotal {n : ℤ} (x : X.TotalChain a n) : X.Totalization a :=
  DirectSum.mk _ (Finset.range x.2.2.choose) fun p => x.1 p.1

theorem toTotal_apply {n : ℤ} (x : X.TotalChain a n) (p : ℕ) : toTotal x p = x.1 p := by
  rcases lt_or_ge p x.2.2.choose with hp | hp
  · exact DirectSum.mk_apply_of_mem (Finset.mem_range.2 hp)
  · exact (DirectSum.mk_apply_of_notMem (fun h => (Finset.mem_range.1 h).not_ge hp)).trans
      (x.2.2.choose_spec p hp).symm

/-- The part of total degree `n` of an element, as a chain. -/
noncomputable def ofTotal (n : ℤ) (x : X.Totalization a) : X.TotalChain a n :=
  ⟨fun p => totalPart X a n x p, fun p => DGModule.component_mem _ _ _, by
    classical
    refine ⟨(DFinsupp.support x).sup id + 1, fun p hp => ?_⟩
    have : x p = 0 := by
      by_contra hx
      have := Finset.le_sup (f := id) (DFinsupp.mem_support_toFun x p |>.2 hx)
      simp at this
      omega
    change (X.levelModule a p).component (n - p) (x p) = 0
    rw [this]
    exact map_zero _⟩

theorem toTotal_ofTotal (n : ℤ) (x : X.Totalization a) :
    toTotal (ofTotal n x) = totalPart X a n x :=
  DFinsupp.ext fun p => toTotal_apply _ p

theorem totalPart_toTotal {n : ℤ} (x : X.TotalChain a n) :
    totalPart X a n (toTotal x) = toTotal x :=
  DFinsupp.ext fun p => by
    rw [totalPart_apply, toTotal_apply]
    exact DGModule.component_of_mem (x.2.1 p)

/-- The boundary of a chain is the total differential. -/
theorem boundary_eq_totalMap {n : ℤ} (x : X.TotalChain a n) (p : ℕ) :
    x.boundary p = totalMap (X.moduleAt a) (X.differentialAt a) (toTotal x) p := by
  rw [totalMap_apply, faceSum_apply, toTotal_apply, toTotal_apply, TotalChain.boundary,
    add_comm (((-1 : ℤ) ^ p) • _)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  exact (MultilinearMap.extend_apply_mem _ _ _ _ (x.2.1 (p + 1))).symm

variable (h : X ⟶ Y) (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a})

/-- The image of a chain is the map of simplicial modules. -/
theorem image_eq_totalHom {n : ℤ} (x : X.TotalChain a n) (p : ℕ) :
    x.image h b p = totalHom (X.moduleAt a) (homAt h ha) (toTotal x) p := by
  rw [totalHom_apply, toTotal_apply]
  exact (MultilinearMap.extend_apply_mem _ _ _ _ (x.2.1 p)).symm

/-- The map of simplicial modules keeps the total degree. -/
theorem totalPart_totalHom (n : ℤ) (x : X.Totalization a) :
    totalPart Y b n (totalHom (X.moduleAt a) (homAt h ha) x) =
      totalHom (X.moduleAt a) (homAt h ha) (totalPart X a n x) := by
  refine DFinsupp.ext fun p => ?_
  let L : (X.levelModule a p).carrier →+ (Y.levelModule b p).carrier := levelHom h ha (op ⦋p⦌)
  have key : ∀ u : (X.levelModule a p).carrier,
      (Y.levelModule b p).component (n - p) (L u) =
        L ((X.levelModule a p).component (n - p) u) := fun u => by
    induction u using DGModule.induction_on with
    | h₀ => simp
    | hadd u v hu hv => simp [hu, hv]
    | hmem j u hu =>
      have hu' : L u ∈ (Y.levelModule b p).deg j :=
        MultilinearMap.extend_mem _ (fibre_app_positionAt h ha _) hu
      rcases eq_or_ne j (n - p) with rfl | hj
      · rw [DGModule.component_of_mem hu, DGModule.component_of_mem hu']
      · rw [DGModule.component_of_mem_ne hu hj, map_zero,
          DGModule.component_of_mem_ne hu' hj]
  refine (congrArg (fun v => (Y.levelModule b p).component (n - p) v)
    (totalHom_apply (X.moduleAt a) (homAt h ha) x p)).trans ((key (x p)).trans ?_)
  exact (totalHom_apply (X.moduleAt a) (homAt h ha) (totalPart X a n x) p).symm

/-- The condition on chains, at one position and all degrees. -/
def IsTotalQuasiIsoAt (h : X ⟶ Y) (a : Fin (X.obj.obj (op ⦋0⦌)).index.card)
    (b : Fin (Y.obj.obj (op ⦋0⦌)).index.card) : Prop :=
  ∀ n : ℤ,
    (∀ y : Y.TotalChain b n, (∀ p, y.boundary p = 0) →
      ∃ x : X.TotalChain a n, (∀ p, x.boundary p = 0) ∧
        ∃ z : Y.TotalChain b (n + 1), ∀ p, z.boundary p = x.image h b p - y.1 p) ∧
    ∀ x : X.TotalChain a n, (∀ p, x.boundary p = 0) →
      (∃ z : Y.TotalChain b (n + 1), ∀ p, z.boundary p = x.image h b p) →
        ∃ w : X.TotalChain a (n + 1), ∀ p, w.boundary p = x.1 p

include ha in
/-- **The total complexes have isomorphic homology exactly when the totalizations do.** -/
theorem isTotalEquiv_homAt_iff :
    IsTotalEquiv (homAt h ha) (X.differentialAt a) (restrictDifferential h b) ↔
      IsTotalQuasiIsoAt h a b := by
  let DX := totalMap (X.moduleAt a) (X.differentialAt a)
  let DY := totalMap (Y.moduleAt b) (Y.differentialAt b)
  let G : X.Totalization a →+ Y.Totalization b := totalHom (X.moduleAt a) (homAt h ha)
  change ((∀ y : Y.Totalization b, DY y = 0 → ∃ x, DX x = 0 ∧ ∃ z, DY z = G x - y) ∧
    ∀ x : X.Totalization a, DX x = 0 → (∃ z, DY z = G x) → ∃ w, DX w = x) ↔ _
  have hbd : ∀ {n : ℤ} {x : X.TotalChain a n}, (∀ p, x.boundary p = 0) ↔ DX (toTotal x) = 0 :=
    fun {n x} => ⟨fun e => DFinsupp.ext fun p => (boundary_eq_totalMap x p).symm.trans (e p),
      fun e p => (boundary_eq_totalMap x p).trans (congrArg (fun z : X.Totalization a => z p) e)⟩
  have hbd' : ∀ {n : ℤ} {y : Y.TotalChain b n}, (∀ p, y.boundary p = 0) ↔ DY (toTotal y) = 0 :=
    fun {n y} => ⟨fun e => DFinsupp.ext fun p => (boundary_eq_totalMap y p).symm.trans (e p),
      fun e p => (boundary_eq_totalMap y p).trans (congrArg (fun z : Y.Totalization b => z p) e)⟩
  have himg : ∀ {n : ℤ} (x : X.TotalChain a n) (z : Y.TotalChain b (n + 1)) (v : Y.Totalization b),
      (∀ p, z.boundary p = x.image h b p - (show (Y.levelModule b p).carrier from v p)) ↔ DY (toTotal z) = G (toTotal x) - v :=
    fun {n} x z v => ⟨fun e => DFinsupp.ext fun p => by
      rw [← boundary_eq_totalMap, e p, image_eq_totalHom h ha]
      exact (DFinsupp.sub_apply _ _ _).symm,
    fun e p => by
      rw [boundary_eq_totalMap, image_eq_totalHom h ha]
      exact (congrArg (fun w : Y.Totalization b => w p) e).trans (DFinsupp.sub_apply _ _ _)⟩
  constructor
  · rintro ⟨h₁, h₂⟩ n
    refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
    · obtain ⟨x, hx, z, hz⟩ := h₁ _ (hbd'.1 hy)
      refine ⟨ofTotal n x, hbd.2 ?_, ofTotal (n + 1) z, ?_⟩
      · rw [toTotal_ofTotal]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
        exact (totalPart_totalMap m x).symm.trans ((congrArg _ hx).trans (map_zero _))
      · have e : DY (toTotal (ofTotal (n + 1) z)) = G (toTotal (ofTotal n x)) - toTotal y := by
          rw [toTotal_ofTotal, toTotal_ofTotal]
          refine (totalPart_totalMap n z).symm.trans ((congrArg _ hz).trans ?_)
          rw [map_sub, totalPart_toTotal]
          exact congrArg (· - _) (totalPart_totalHom h ha n x)
        intro p
        rw [(himg _ _ _).2 e p, toTotal_apply]
    · obtain ⟨w, hw⟩ := h₂ _ (hbd.1 hx) ⟨toTotal z, by
        have e := (himg x z 0).1 fun p => (hz p).trans (sub_zero _).symm
        rwa [sub_zero] at e⟩
      refine ⟨ofTotal (n + 1) w, fun p => ?_⟩
      rw [boundary_eq_totalMap, toTotal_ofTotal, ← toTotal_apply x]
      exact congrArg (fun z : X.Totalization a => z p)
        ((totalPart_totalMap n w).symm.trans ((congrArg _ hw).trans (totalPart_toTotal x)))
  · intro H
    refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
    · obtain ⟨s, hs⟩ := exists_sum_totalPart y
      have hcyc : ∀ n, DY (toTotal (ofTotal n y)) = 0 := fun n => by
        rw [toTotal_ofTotal]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
        exact (totalPart_totalMap m y).symm.trans ((congrArg _ hy).trans (map_zero _))
      choose x hx z hz using fun n => (H n).1 (ofTotal n y) (hbd'.2 (hcyc n))
      refine ⟨∑ n ∈ s, toTotal (x n), ?_, ∑ n ∈ s, toTotal (z n), ?_⟩
      · rw [map_sum]
        exact Finset.sum_eq_zero fun n _ => hbd.1 (hx n)
      · rw [map_sum, map_sum]
        conv_rhs => rw [hs, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        refine (himg (x n) (z n) (totalPart Y b n y)).1 fun p => ?_
        exact hz n p
    · obtain ⟨s, hs⟩ := exists_sum_totalPart x
      have hcyc : ∀ n, DX (toTotal (ofTotal n x)) = 0 := fun n => by
        rw [toTotal_ofTotal]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
        exact (totalPart_totalMap m x).symm.trans ((congrArg _ hx).trans (map_zero _))
      have hb : ∀ n, ∃ w : X.TotalChain a (n + 1),
          ∀ p, w.boundary p = (ofTotal n x).1 p := fun n => by
        refine (H n).2 _ (hbd.2 (hcyc n)) ⟨ofTotal (n + 1) z, fun p => ?_⟩
        rw [boundary_eq_totalMap, toTotal_ofTotal, image_eq_totalHom h ha, toTotal_ofTotal]
        exact congrArg (fun w : Y.Totalization b => w p)
          ((totalPart_totalMap n z).symm.trans ((congrArg _ hz).trans
            (totalPart_totalHom h ha n x)))
      choose w hw using hb
      refine ⟨∑ n ∈ s, toTotal (w n), ?_⟩
      rw [map_sum]
      conv_rhs => rw [hs]
      refine Finset.sum_congr rfl fun n _ => DFinsupp.ext fun p => ?_
      exact (boundary_eq_totalMap (w n) p).symm.trans (hw n p)

/-- A total quasi-isomorphism is one at every position. -/
theorem isTotalQuasiIso_iff :
    IsTotalQuasiIso h ↔ IsIso (h.hom.app (op ⦋0⦌)).indexHom ∧
      ∀ a b, (h.hom.app (op ⦋0⦌)).indexHom a = some b → IsTotalQuasiIsoAt h a b :=
  Iff.rfl

end DerivedGeometry.SimplicialModuleTuple
