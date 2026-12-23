/-
The unit and the counit of Koszul duality for a polynomial algebra in one variable.
-/
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.QuasiIso

/-!
# The counit of Koszul duality

A module `N` over the exterior algebra is quasi-isomorphic to the tensor product with `k` of the
power series with coefficients in `N`.

## Main statements

All names are in `ComplementaryLemmas.KoszulLine`.

* `quasiIsomorphisms_tensorFunctor_map_polynomialInclusion`: after the tensor product with `k`,
  polynomials are quasi-isomorphic to power series.
* `quasiIsomorphisms_counitInverse`: the map from `N` to the tensor product with `k` of its power
  series is a quasi-isomorphism.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable {k : Type u} [Field k]

attribute [local instance] scalarModule

section Parts

variable (M : DGModule (polynomialAlgebra k))

/-- The part `a` of `a + ε b`. -/
def fstPart : (tensorObj M).carrier →+ M.carrier := AddMonoidHom.fst _ _

/-- The part `b` of `a + ε b`. -/
def sndPart : (tensorObj M).carrier →+ M.carrier := AddMonoidHom.snd _ _

variable {M}

theorem fstPart_smul (c : k) (q : (tensorObj M).carrier) : fstPart M (c • q) = c • fstPart M q := by
  change (algebraMap k (DualNumber k) c).fst • fstPart M q +
    (algebraMap k (DualNumber k) c).snd • sndPart M q = _
  rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_smul,
    add_zero]

theorem sndPart_smul (c : k) (q : (tensorObj M).carrier) : sndPart M (c • q) = c • sndPart M q := by
  change (algebraMap k (DualNumber k) c).fst • sndPart M q = _
  rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]

theorem fstPart_y_smul (q : (tensorObj M).carrier) : fstPart M (y k • q) = sndPart M q := by
  change (TrivSqZeroExt.inr 1 : DualNumber k).fst • fstPart M q +
    (TrivSqZeroExt.inr 1 : DualNumber k).snd • sndPart M q = _
  rw [TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_smul, one_smul, zero_add]

theorem sndPart_y_smul (q : (tensorObj M).carrier) : sndPart M (y k • q) = 0 := by
  change (TrivSqZeroExt.inr 1 : DualNumber k).fst • sndPart M q = _
  rw [TrivSqZeroExt.fst_inr, zero_smul]

theorem fstPart_d (q : (tensorObj M).carrier) :
    fstPart M ((tensorObj M).d q) = M.d (fstPart M q) + x k • sndPart M q := rfl

theorem sndPart_d (q : (tensorObj M).carrier) :
    sndPart M ((tensorObj M).d q) = -M.d (sndPart M q) := rfl

end Parts

/-- A map of `k[x]`-modules without `x`-torsion that is bijective modulo `x` becomes a
quasi-isomorphism after the tensor product with `k`. -/
theorem quasiIsomorphisms_tensorFunctor_map_of_mod {X Y : DGModule (polynomialAlgebra k)}
    {f : X ⟶ Y} (hX : ∀ a : X.carrier, x k • a = 0 → a = 0)
    (hY : ∀ b : Y.carrier, x k • b = 0 → b = 0)
    (h₁ : ∀ n, ∀ b ∈ Y.deg n, ∃ a ∈ X.deg n, ∃ c ∈ Y.deg (n + 1 + 1),
      b = f.toLinearMap a + x k • c)
    (h₂ : ∀ n, ∀ a ∈ X.deg n, ∀ c, f.toLinearMap a = x k • c → ∃ a' ∈ X.deg (n + 1 + 1),
      a = x k • a') :
    DGModule.quasiIsomorphisms _ (tensorFunctor.map f) := by
  have hX' {a b : X.carrier} (h : x k • a = x k • b) : a = b :=
    sub_eq_zero.1 (hX _ (by rw [smul_sub, h, sub_self]))
  have hY' {a b : Y.carrier} (h : x k • a = x k • b) : a = b :=
    sub_eq_zero.1 (hY _ (by rw [smul_sub, h, sub_self]))
  refine fun n => ⟨?_, ?_⟩
  · rintro ⟨a', b'⟩ ⟨⟨ha', hb'⟩, h⟩
    obtain ⟨h, h'⟩ : Y.d a' + x k • b' = 0 ∧ -Y.d b' = 0 := Prod.ext_iff.1 h
    obtain ⟨a, ha, c', hc', rfl⟩ := h₁ n a' ha'
    have hfa : f.toLinearMap (X.d a) = x k • -(b' + Y.d c') := by
      rw [f.map_d, smul_neg, smul_add, ← d_x_smul, eq_neg_iff_add_eq_zero, ← h, map_add]
      abel
    obtain ⟨b, hb, hab⟩ := h₂ (n - 1) _ (X.d_mem ha) _ hfa
    rw [sub_add_cancel] at hb
    have hfb : f.toLinearMap b = -(b' + Y.d c') := hY' (by rw [← map_smul, ← hab, hfa])
    refine ⟨(a, -b), ⟨⟨ha, (X.deg _).neg_mem hb⟩, Prod.ext ?_ ?_⟩, (0, -c'),
      ⟨zero_mem _, (Y.deg _).neg_mem hc'⟩, Prod.ext ?_ ?_⟩
    · change X.d a + x k • -b = 0
      rw [hab, smul_neg, add_neg_cancel]
    · change -X.d (-b) = 0
      rw [map_neg, neg_neg]
      exact hX _ (by rw [← d_x_smul, ← hab, X.d_d])
    · change Y.d 0 + x k • -c' = f.toLinearMap a - (f.toLinearMap a + x k • c')
      rw [map_zero, smul_neg]
      abel
    · change -Y.d (-c') = f.toLinearMap (-b) - b'
      rw [map_neg, map_neg, hfb]
      abel
  · rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, h⟩ ⟨⟨u', v'⟩, ⟨hu', hv'⟩, h'⟩
    obtain ⟨h, h₀⟩ : X.d a + x k • b = 0 ∧ -X.d b = 0 := Prod.ext_iff.1 h
    obtain ⟨h', h₀'⟩ : Y.d u' + x k • v' = f.toLinearMap a ∧ -Y.d v' = f.toLinearMap b :=
      Prod.ext_iff.1 h'
    obtain ⟨u, hu, w', hw', rfl⟩ := h₁ _ u' hu'
    have hfa : f.toLinearMap (a - X.d u) = x k • (Y.d w' + v') := by
      rw [map_sub, ← h', f.map_d, map_add, d_x_smul, smul_add]
      abel
    have hdu : X.d u ∈ X.deg n := by
      have := X.d_mem hu
      rwa [add_sub_cancel_right] at this
    obtain ⟨v, hv, hav⟩ := h₂ n _ ((X.deg n).sub_mem ha hdu) _ hfa
    refine ⟨(u, v), ⟨hu, hv⟩, Prod.ext ?_ ?_⟩
    · change X.d u + x k • v = a
      rw [← hav, add_sub_cancel]
    · change -X.d v = b
      refine hX' ?_
      rw [smul_neg, ← d_x_smul, ← hav, map_sub, X.d_d, sub_zero, neg_eq_iff_add_eq_zero, h]

variable {N : DGModule (exteriorAlgebra k)} {p : Prop}

theorem eq_zero_of_x_smul_series (f : (series N p).carrier) (h : x k • f = 0) : f = 0 :=
  Subtype.ext (funext fun i =>
    congrFun ((coe_x_smul f).symm.trans (congrArg Subtype.val h)) (i + 1))

/-- The sequence with the first member `n` and all others `0`. -/
def constantSeries (n : N.carrier) : ℕ → N.carrier
  | 0 => n
  | _ + 1 => 0

theorem constantSeries_mem {m : ℤ} {n : N.carrier} (hn : n ∈ N.deg m) :
    constantSeries n ∈ seriesDegree N p m := by
  refine ⟨fun i => ?_, fun _ => ⟨1, fun i hi => ?_⟩⟩
  · cases i with
    | zero =>
      rw [Nat.cast_zero, mul_zero, add_zero]
      exact hn
    | succ i => exact zero_mem _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rfl

theorem tail_mem {m : ℤ} {f : ℕ → N.carrier} (hf : f ∈ seriesDegree N p m) :
    (fun i => f (i + 1)) ∈ seriesDegree N p (m + 1 + 1) := by
  refine ⟨fun i => ?_, fun h => (hf.2 h).imp fun L hL i hi => hL _ (Nat.le_succ_of_le hi)⟩
  rw [show m + 1 + 1 + 2 * (i : ℤ) = m + 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
  exact hf.1 (i + 1)

/-- The inclusion of the polynomials in the power series is bijective modulo the variable. -/
theorem quasiIsomorphisms_tensorFunctor_map_polynomialInclusion :
    DGModule.quasiIsomorphisms _ (tensorFunctor.map (polynomialInclusion.app N)) := by
  refine quasiIsomorphisms_tensorFunctor_map_of_mod eq_zero_of_x_smul_series
    eq_zero_of_x_smul_series (fun n f hf => ?_) fun n f hf g hfg => ?_
  · refine ⟨⟨constantSeries (f.1 0), mem_seriesCarrier (n := n) (constantSeries_mem ?_)⟩,
      constantSeries_mem ?_, ⟨fun i => f.1 (i + 1), mem_seriesCarrier (tail_mem hf)⟩, tail_mem hf,
      Subtype.ext (Eq.trans (funext fun i => ?_)
        (congrArg (constantSeries (f.1 0) + ·) (coe_x_smul _).symm))⟩
    · simpa using hf.1 0
    · simpa using hf.1 0
    · cases i with
      | zero => exact (add_zero _).symm
      | succ i => exact (zero_add _).symm
  · have h : f.1 = shiftMap k N.carrier g.1 := (congrArg Subtype.val hfg).trans (coe_x_smul g)
    refine ⟨⟨fun i => f.1 (i + 1), mem_seriesCarrier (tail_mem hf)⟩, tail_mem hf,
      Subtype.ext (Eq.trans (funext fun i => ?_) (coe_x_smul _).symm)⟩
    cases i with
    | zero => exact congrFun h 0
    | succ i => rfl

/-- Leaving out the first term changes the differential by a constant. -/
theorem seriesD_succ (f : ℕ → N.carrier) :
    (fun i => seriesD N f (i + 1)) =
      seriesD N (fun i => f (i + 1)) - constantSeries (y k • f 0) := by
  funext i
  cases i with
  | zero =>
    change _ - _ = _ - y k • (0 : N.carrier) - _
    rw [smul_zero, sub_zero]
    rfl
  | succ i => exact (sub_zero _).symm

theorem constantSeries_zero : constantSeries (0 : N.carrier) = 0 :=
  funext fun i => by cases i <;> rfl

theorem constantSeries_add (m n : N.carrier) :
    constantSeries (m + n) = constantSeries m + constantSeries n :=
  funext fun i => by
    cases i with
    | zero => rfl
    | succ i => exact (add_zero _).symm

theorem constantSeries_smul (c : k) (n : N.carrier) :
    constantSeries (c • n) = c • constantSeries n :=
  funext fun i => by
    cases i with
    | zero => rfl
    | succ i => exact (smul_zero _).symm

theorem seriesD_constantSeries (n : N.carrier) :
    seriesD N (constantSeries n) =
      constantSeries (N.d n) - shiftMap k N.carrier (constantSeries (y k • n)) := by
  funext i
  match i with
  | 0 => exact congrArg (N.d n - ·) (smul_zero (y k))
  | 1 => exact congrArg (· - y k • n) (map_zero N.d)
  | _ + 2 => exact congrArg₂ (· - ·) (map_zero N.d) (smul_zero (y k))

variable (p) in
theorem constantSeries_mem_carrier (n : N.carrier) : constantSeries n ∈ seriesCarrier N p := by
  induction n using DGModule.induction_on with
  | h₀ => exact constantSeries_zero (N := N) ▸ zero_mem _
  | hmem m n hn => exact mem_seriesCarrier (constantSeries_mem hn)
  | hadd m n hm hn => exact constantSeries_add m n ▸ add_mem hm hn

variable (N) in
/-- The constant power series. -/
def constantMap : N.carrier →+ (series N False).carrier :=
  AddMonoidHom.mk' (fun n => ⟨constantSeries n, constantSeries_mem_carrier False n⟩) fun m n =>
    Subtype.ext (constantSeries_add m n)

theorem constantMap_smul (c : k) (n : N.carrier) : constantMap N (c • n) = c • constantMap N n :=
  Subtype.ext ((constantSeries_smul c n).trans (coe_smul c (constantMap N n)).symm)

theorem d_constantMap (n : N.carrier) :
    (series N False).d (constantMap N n) =
      constantMap N (N.d n) - x k • constantMap N (y k • n) :=
  Subtype.ext ((seriesD_constantSeries n).trans (congrArg (constantSeries (N.d n) - ·)
    (coe_x_smul (constantMap N (y k • n))).symm))

theorem neg_d_constantMap_y_smul (n : N.carrier) :
    -(series N False).d (constantMap N (y k • n)) = constantMap N (y k • N.d n) := by
  rw [d_constantMap, d_y_smul, y_smul_y_smul, map_zero, smul_zero, sub_zero, map_neg, neg_neg]

variable (N) in
/-- The element `(n, y n)` of `N[[x]] ⊕ ε N[[x]]`. -/
def constantPair : N.carrier →+ (tensorObj (series N False)).carrier :=
  (constantMap N).prod ((constantMap N).comp (DistribSMul.toAddMonoidHom N.carrier (y k)))

variable (k) in
/-- A module maps to the tensor product with `k` of its power series. -/
def counitInverse : 𝟭 (DGModule (exteriorAlgebra k)) ⟶ seriesFunctor k False ⋙ tensorFunctor where
  app N :=
    { toLinearMap :=
        { constantPair N with
          map_smul' := map_smul_of_y (constantPair N)
            (fun c n => Prod.ext
              ((constantMap_smul c n).trans (fstPart_smul c (constantPair N n)).symm)
              (((congrArg (constantMap N) (y_smul_smul N c n)).trans (constantMap_smul c _)).trans
                (sndPart_smul c (constantPair N n)).symm))
            fun n => Prod.ext (fstPart_y_smul (constantPair N n)).symm
              (((congrArg (constantMap N) (y_smul_y_smul N n)).trans (map_zero _)).trans
                (sndPart_y_smul (constantPair N n)).symm) }
      map_mem := fun {m n} hn => ⟨constantSeries_mem hn, constantSeries_mem (by
        rw [add_comm]
        exact N.smul_mem y_mem hn)⟩
      map_d := fun n => Prod.ext
        ((sub_add_cancel _ _).symm.trans (congrArg (· + x k • constantMap N (y k • n))
          (d_constantMap n).symm)) (neg_d_constantMap_y_smul n).symm }
  naturality N N' φ := DGModule.hom_ext fun n => by
    have h (n : N.carrier) : constantMap N' (φ.toLinearMap n) =
        ((seriesFunctor k False).map φ).toLinearMap (constantMap N n) :=
      Subtype.ext (funext fun i => by
        cases i with
        | zero => rfl
        | succ i => exact (map_zero φ.toLinearMap).symm)
    exact Prod.ext (h n) ((congrArg (constantMap N') (map_smul φ.toLinearMap _ n).symm).trans (h _))

/-- A module is quasi-isomorphic to the tensor product with `k` of its power series. -/
theorem quasiIsomorphisms_counitInverse :
    DGModule.quasiIsomorphisms _ ((counitInverse k).app N) := by
  refine fun n => ⟨?_, fun (m : N.carrier) hm => ?_⟩
  · rintro ⟨(f : (series N False).carrier), (g : (series N False).carrier)⟩ ⟨⟨hf, -⟩, h⟩
    have h' : seriesD N f.1 = -shiftMap k N.carrier g.1 :=
      (eq_neg_of_add_eq_zero_left (congrArg Subtype.val (congrArg Prod.fst h))).trans
        (congrArg Neg.neg (coe_x_smul g))
    let t : (series N False).carrier := ⟨fun i => f.1 (i + 1), mem_seriesCarrier (tail_mem hf)⟩
    have ht : t ∈ (series N False).deg (n + 1 + 1) := tail_mem hf
    have hn : f.1 0 ∈ N.deg n := by simpa using hf.1 0
    have hdn : N.d (f.1 0) = 0 := by
      have := congrFun h' 0
      change N.d (f.1 0) - y k • (0 : N.carrier) = -0 at this
      rwa [smul_zero, sub_zero, neg_zero] at this
    have hdt : (series N False).d t = constantMap N (y k • f.1 0) - g := Subtype.ext (by
      refine (sub_eq_iff_eq_add.1 (seriesD_succ f.1).symm).trans (funext fun i => ?_)
      change seriesD N f.1 (i + 1) + constantSeries (y k • f.1 0) i = _ - g.1 i
      rw [h', add_comm, sub_eq_add_neg]
      rfl)
    refine ⟨f.1 0, ⟨hn, hdn⟩, (0, -t), ⟨zero_mem _, ((series N False).deg _).neg_mem ht⟩,
      Prod.ext ?_ ?_⟩
    · change (series N False).d 0 + x k • -t = constantMap N (f.1 0) - f
      rw [map_zero, zero_add, smul_neg, neg_eq_iff_eq_neg, neg_sub]
      refine Subtype.ext ((coe_x_smul t).trans (funext fun i => ?_))
      cases i with
      | zero => exact (sub_self _).symm
      | succ i => exact (sub_zero _).symm
    · change -(series N False).d (-t) = constantMap N (y k • f.1 0) - g
      rw [map_neg, neg_neg, hdt]
  · rintro ⟨⟨(u : (series N False).carrier), (v : (series N False).carrier)⟩, ⟨hu, -⟩, h⟩
    refine ⟨u.1 0, by simpa using hu.1 0, ?_⟩
    have h' : N.d (u.1 0) - y k • (0 : N.carrier) +
        ((x k • v : (series N False).carrier) : seriesCarrier N False).1 0 = m :=
      congrFun (congrArg Subtype.val (congrArg Prod.fst h)) 0
    rwa [coe_x_smul, smul_zero, sub_zero, show shiftMap k N.carrier v.1 0 = 0 from rfl,
      add_zero] at h'

end ComplementaryLemmas.KoszulLine
