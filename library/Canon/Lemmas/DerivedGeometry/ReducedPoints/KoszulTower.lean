import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinUniversal
import Canon.Lemmas.DerivedGeometry.ReducedPoints.BoundedTorsion

/-!
# The Koszul pro-system of the powers of finitely many elements

For a tower of commutative dg algebras `F n` with a compatible family of cycles `u n` of degree
zero, the algebras `(F n)[y]`, `d y = (u n) ^ n`, form a tower again, the transition maps sending
`y` to `(u n) ^ (m - n) y`. If the homology of `F` is pro-zero in a positive degree then so is
that of the new tower, as soon as the elements killed by powers of `u` in the degree below are
pro-zero; in degree zero this holds when `H₀` is Noetherian. So for a connective algebra `A`
without higher homology and with Noetherian `H₀(A)` the Koszul algebras of the powers of a list of
`r` cycles have pro-zero homology in positive degrees and none above `r`: the pro-system of the
derived quotients by the powers is that of the ordinary ones.

## Main definitions

* `CommDGAlgCat.IsProZero F q`: the homology of the tower `F` in degree `q` is pro-zero.
* `CommDGAlgCat.adjoinPowers F u hu`: the tower `(F n)[y]`, `d y = (u n) ^ n`.
* `CommDGAlgCat.koszulStage l`: the tower of Koszul algebras of the powers of a list.

## Main results

* `CommDGAlgCat.isProZero_koszulStage`, `CommDGAlgCat.cycles_le_boundaries_koszulStage`.
-/

universe u v

open CategoryTheory Opposite

namespace CommDGAlgCat

variable {k : Type u} [CommRing k]

section

variable (F : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k)

/-- The transition map of a tower, from a later stage to an earlier one. -/
abbrev towerMap {n m : ℕ} (h : n ≤ m) : F.obj (op m) ⟶ F.obj (op n) :=
  F.map (homOfLE h).op

/-- Transition maps compose. -/
theorem towerMap_trans {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) (z : (F.obj (op l)).obj.carrier) :
    (towerMap F (h.trans h')).hom.toAlgHom z =
      (towerMap F h).hom.toAlgHom ((towerMap F h').hom.toAlgHom z) :=
  congrArg (fun f : F.obj (op l) ⟶ F.obj (op n) => f.hom.toAlgHom z)
    (F.map_comp (homOfLE h').op (homOfLE h).op)

/-- The homology of a tower in degree `q` is pro-zero: for each stage the cycles of some later
stage become boundaries in it. -/
def IsProZero (q : ℤ) : Prop :=
  ∀ n, ∃ m, ∃ h : n ≤ m, ∀ z ∈ homogeneousCycles (F.obj (op m)) q,
    (towerMap F h).hom.toAlgHom z ∈ homogeneousBoundaries (F.obj (op n)) q

variable (w : ∀ n : ℕ, zeroCycles (F.obj (op n)))

/-- The part of the homology in degree `q` killed by the powers of `w` is pro-zero for the
transition maps multiplied by powers of `w`. -/
def IsTorsionProZero (q : ℤ) : Prop :=
  ∀ n, ∃ m, ∃ h : n ≤ m, ∀ z ∈ homogeneousCycles (F.obj (op m)) q,
    z * ((w m) ^ m).1 ∈ homogeneousBoundaries (F.obj (op m)) q →
      (towerMap F h).hom.toAlgHom z * ((w n) ^ (m - n)).1 ∈
        homogeneousBoundaries (F.obj (op n)) q

variable {F}

/-- Pro-zero homology has pro-zero torsion. -/
theorem IsProZero.isTorsionProZero {q : ℤ} (hF : IsProZero F q) : IsTorsionProZero F w q := by
  intro n
  obtain ⟨m, h, hm⟩ := hF n
  exact ⟨m, h, fun z hz _ => mul_zeroCycle_mem_boundaries (hm z hz) _⟩

variable {w}

/-- In degree zero the torsion is pro-zero when `H₀` is Noetherian. -/
theorem isTorsionProZero_zero
    (hw : ∀ {n m : ℕ} (h : n ≤ m), zeroCyclesMap (towerMap F h) (w m) = w n)
    (hN : ∀ n, IsNoetherianRing (F.obj (op n)).zeroHomology) : IsTorsionProZero F w 0 := by
  intro n
  have := hN n
  let π := toZeroHomology (F.obj (op n))
  have hπ : ∀ x, π x = 0 ↔ x.1 ∈ homogeneousBoundaries (F.obj (op n)) 0 := fun x =>
    (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries _)).trans Iff.rfl
  obtain ⟨c, hc⟩ := IsNoetherianRing.exists_pow_mul_eq_zero_bound (π (w n))
  refine ⟨n + c, Nat.le_add_right n c, fun z hz hzw => ?_⟩
  let x : zeroCycles (F.obj (op n)) :=
    zeroCyclesMap (towerMap F (Nat.le_add_right n c)) ⟨z, hz.1, LinearMap.mem_ker.1 hz.2⟩
  have hxw : π (w n) ^ (n + c) * π x = 0 := by
    rw [← map_pow, ← map_mul, hπ]
    have h := map_mem_boundaries (towerMap F (Nat.le_add_right n c)) hzw
    rw [← hw (Nat.le_add_right n c), ← map_pow, mul_comm]
    rwa [map_mul] at h
  have hx := hc _ _ hxw
  rw [← map_pow, ← map_mul, hπ, mul_comm] at hx
  rw [Nat.add_sub_cancel_left]
  exact hx

end

namespace OddExtension

variable {B : CommDGAlgCat.{u} k} (G : zeroCycles B)

/-- A cycle of `B[y]` whose coefficient of `y` bounds is homologous to a cycle of `B`. -/
theorem exists_cycle_sub_mem_boundaries {q : ℤ} {z : (adjoinOdd G).obj.carrier}
    (hz : z ∈ homogeneousCycles (adjoinOdd G) q)
    (hb : (show OddExtension B from z).snd ∈ homogeneousBoundaries B (q - 1)) :
    ∃ a ∈ homogeneousCycles B q,
      z - (toAdjoinOdd G).hom.toAlgHom a ∈ homogeneousBoundaries (adjoinOdd G) q := by
  obtain ⟨x, x'⟩ : OddExtension B := z
  obtain ⟨c, hc, hcd⟩ := hb
  rw [sub_add_cancel] at hc
  have hd₁ : B.obj.d x + degreeSign B x' * G.1 = 0 :=
    congrArg OddExtension.fst (show OddExtension.d G ⟨x, x'⟩ = 0 from hz.2)
  have hcd' : B.obj.d c = x' := hcd
  refine ⟨x - degreeSign B c * G.1, ⟨sub_mem (mem_deg.1 hz.1).1 ?_, ?_⟩,
    (⟨0, c⟩ : OddExtension B), mem_deg.2 ⟨zero_mem _, by rwa [add_sub_cancel_right]⟩, ?_⟩
  · rw [degreeSign_apply hc, ← add_zero q]
    exact SetLike.mul_mem_graded (zsmul_mem hc _) G.2.1
  · show B.obj.d (x - degreeSign B c * G.1) = 0
    rw [map_sub, d_mul_cycle, ← hd₁, ← hcd', degreeSign_d, neg_mul]
    abel
  · refine OddExtension.ext (B := B) ?_ ?_
    · show B.obj.d 0 + degreeSign B c * G.1 = x + -(x - degreeSign B c * G.1)
      rw [map_zero, zero_add]
      abel
    · show B.obj.d c = x' + -(0 : B.obj.carrier)
      rw [hcd', neg_zero, add_zero]

/-- The coefficient of `y` in a cycle is a cycle killed by `G` in homology. -/
theorem snd_cycle {q : ℤ} {z : (adjoinOdd G).obj.carrier}
    (hz : z ∈ homogeneousCycles (adjoinOdd G) q) :
    (show OddExtension B from z).snd ∈ homogeneousCycles B (q - 1) ∧
      (show OddExtension B from z).snd * G.1 ∈ homogeneousBoundaries B (q - 1) := by
  obtain ⟨x, x'⟩ : OddExtension B := z
  have hd₁ : B.obj.d x + degreeSign B x' * G.1 = 0 :=
    congrArg OddExtension.fst (show OddExtension.d G ⟨x, x'⟩ = 0 from hz.2)
  have hd₂ : B.obj.d x' = 0 := congrArg OddExtension.snd (show OddExtension.d G ⟨x, x'⟩ = 0 from hz.2)
  have hx' : x' ∈ B.obj.deg (q - 1) := (mem_deg.1 hz.1).2
  refine ⟨⟨hx', hd₂⟩, ?_⟩
  show x' * G.1 ∈ _
  have : x' * G.1 = ((q - 1).negOnePow : ℤ) • (degreeSign B x' * G.1) := by
    rw [degreeSign_apply hx', smul_mul_assoc, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
  rw [this, eq_neg_of_add_eq_zero_right hd₁]
  refine zsmul_mem (neg_mem (mem_homogeneousBoundaries.2 ⟨x, ?_, rfl⟩)) _
  rw [sub_add_cancel]
  exact (mem_deg.1 hz.1).1

end OddExtension

/-- Adjoining an odd generator keeps an algebra connective. -/
theorem adjoinOdd_eq_zero_of_neg {B : CommDGAlgCat.{u} k} (G : zeroCycles B)
    (hB : ∀ i : ℤ, i < 0 → ∀ a ∈ B.obj.deg i, a = 0) (i : ℤ) (hi : i < 0)
    (a : (adjoinOdd G).obj.carrier) (ha : a ∈ (adjoinOdd G).obj.deg i) : a = 0 := by
  obtain ⟨h₁, h₂⟩ := OddExtension.mem_deg.1 ha
  exact OddExtension.ext (hB i hi _ h₁) (hB _ (by omega) _ h₂)

/-- `H₀` of `B[y]` is Noetherian if that of the connective algebra `B` is. -/
theorem isNoetherianRing_zeroHomology_adjoinOdd {B : CommDGAlgCat.{u} k} (G : zeroCycles B)
    (hB : ∀ i : ℤ, i < 0 → ∀ a ∈ B.obj.deg i, a = 0) [IsNoetherianRing B.zeroHomology] :
    IsNoetherianRing (adjoinOdd G).zeroHomology := by
  let φ : B.zeroHomology →+* (adjoinOdd G).zeroHomology :=
    Ideal.Quotient.lift (zeroBoundaries B)
      ((toZeroHomology (adjoinOdd G)).comp (zeroCyclesMap (toAdjoinOdd G))).toRingHom fun c hc => by
        refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries _)).2 ?_
        obtain ⟨y, hy, hyc⟩ := hc
        exact ⟨(toAdjoinOdd G).hom.toAlgHom y, (toAdjoinOdd G).hom.map_mem hy,
          ((toAdjoinOdd G).hom.map_d y).symm.trans (congrArg _ hyc)⟩
  refine isNoetherianRing_of_surjective _ _ φ fun c => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective (I := zeroBoundaries _) c
  obtain ⟨a, a'⟩ : OddExtension B := x
  obtain ⟨h₁, h₂⟩ := OddExtension.mem_deg.1 hx.1
  obtain rfl : a' = 0 := hB _ (by norm_num) _ h₂
  have hd : B.obj.d a = 0 := by
    have := congrArg OddExtension.fst (show OddExtension.d G ⟨a, 0⟩ = 0 from hx.2)
    simpa using this
  exact ⟨toZeroHomology B ⟨a, h₁, hd⟩, rfl⟩

section adjoinPowers

variable [Algebra ℚ k] (F : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k) (w : ∀ n : ℕ, zeroCycles (F.obj (op n)))
  (hw : ∀ {n m : ℕ} (h : n ≤ m), zeroCyclesMap (towerMap F h) (w m) = w n)

include hw in
/-- The transition map `y ↦ (w n) ^ (m - n) y` exists. -/
theorem exists_powerMap {n m : ℕ} (h : n ≤ m) :
    ∃ t : adjoinOdd (w m ^ m) ⟶ adjoinOdd (w n ^ n),
      ∀ z : OddExtension (F.obj (op m)),
        t.hom.toAlgHom z = (⟨(towerMap F h).hom.toAlgHom z.fst,
          (towerMap F h).hom.toAlgHom z.snd * (w n ^ (m - n)).1⟩ : OddExtension (F.obj (op n))) := by
  let c := w n ^ (m - n)
  let b : (adjoinOdd (w n ^ n)).obj.deg 1 := ⟨(⟨0, c.1⟩ : OddExtension _),
    OddExtension.mem_deg.2 ⟨zero_mem _, by simpa using c.2.1⟩⟩
  obtain ⟨t, ht, hty⟩ := exists_desc_adjoinOdd (w m ^ m) (towerMap F h ≫ toAdjoinOdd (w n ^ n)) b
    (by
      refine OddExtension.ext (B := F.obj (op n)) ?_ ?_
      · show (F.obj (op n)).obj.d 0 + degreeSign _ c.1 * (w n ^ n).1 =
          (zeroCyclesMap (towerMap F h) (w m ^ m)).1
        rw [map_zero, zero_add, degreeSign_apply c.2.1, Int.negOnePow_zero, Units.val_one,
          one_smul, map_pow, hw h]
        exact congrArg Subtype.val (pow_sub_mul_pow (w n) h)
      · exact c.2.2)
  have hb : t.hom.toAlgHom (oddGenerator (w m ^ m)) = (⟨0, c.1⟩ : OddExtension (F.obj (op n))) := hty
  refine ⟨t, fun z => ?_⟩
  have hι : ∀ a, t.hom.toAlgHom ((toAdjoinOdd (w m ^ m)).hom.toAlgHom a) =
      (⟨(towerMap F h).hom.toAlgHom a, 0⟩ : OddExtension (F.obj (op n))) := fun a =>
    congrArg (fun f : F.obj (op m) ⟶ adjoinOdd (w n ^ n) => f.hom.toAlgHom a) ht
  refine (congrArg t.hom.toAlgHom (adjoinOdd_eq _ z)).trans ?_
  rw [map_add, map_mul, hι, hι, hb]
  refine OddExtension.ext ?_ ?_
  · show _ + (⟨_, 0⟩ * ⟨0, c.1⟩ : OddExtension (F.obj (op n))).fst = _
    simp
  · show (0 : (F.obj (op n)).obj.carrier) +
      (⟨_, 0⟩ * ⟨0, c.1⟩ : OddExtension (F.obj (op n))).snd = _
    simp [c]

/-- The transition map `y ↦ (w n) ^ (m - n) y`. -/
noncomputable def powerMap {n m : ℕ} (h : n ≤ m) :
    adjoinOdd (w m ^ m) ⟶ adjoinOdd (w n ^ n) :=
  (exists_powerMap F w hw h).choose

/-- The transition map on components. -/
theorem powerMap_apply {n m : ℕ} (h : n ≤ m) (z : OddExtension (F.obj (op m))) :
    (powerMap F w hw h).hom.toAlgHom z = (⟨(towerMap F h).hom.toAlgHom z.fst,
      (towerMap F h).hom.toAlgHom z.snd * (w n ^ (m - n)).1⟩ : OddExtension (F.obj (op n))) :=
  (exists_powerMap F w hw h).choose_spec z

/-- The tower `(F n)[y]`, `d y = (w n) ^ n`. -/
noncomputable def adjoinPowers : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k where
  obj n := adjoinOdd (w n.unop ^ n.unop)
  map f := powerMap F w hw (leOfHom f.unop)
  map_id n := by
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun z => ?_))
    have hid : ∀ a, (towerMap F (le_refl n.unop)).hom.toAlgHom a = a := fun a =>
      congrArg (fun f : F.obj n ⟶ F.obj n => f.hom.toAlgHom a) (F.map_id n)
    refine (powerMap_apply F w hw (le_refl n.unop) z).trans ?_
    rw [hid, hid, Nat.sub_self, pow_zero]
    exact OddExtension.ext rfl (mul_one _)
  map_comp {l m n} f g := by
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun z => ?_))
    show (powerMap F w hw _).hom.toAlgHom z =
      (powerMap F w hw _).hom.toAlgHom ((powerMap F w hw _).hom.toAlgHom z)
    refine (powerMap_apply F w hw _ z).trans (Eq.symm ?_)
    refine ((congrArg _ (powerMap_apply F w hw _ z)).trans (powerMap_apply F w hw _ _)).trans ?_
    symm
    refine OddExtension.ext ?_ ?_
    · exact towerMap_trans F (leOfHom g.unop) (leOfHom f.unop) _
    · have hp : (towerMap F (leOfHom g.unop)).hom.toAlgHom (w m.unop ^ (l.unop - m.unop)).1 =
          (w n.unop ^ (l.unop - m.unop)).1 := by
        rw [← hw (leOfHom g.unop), ← map_pow]
        rfl
      show _ = (towerMap F _).hom.toAlgHom (_ * _) * _
      rw [map_mul, hp, mul_assoc, ← towerMap_trans]
      show (towerMap F _).hom.toAlgHom z.snd * _ = _
      rw [← Subalgebra.coe_mul, ← pow_add]
      congr 4
      have := leOfHom g.unop
      have := leOfHom f.unop
      omega

/-- The inclusion of the old tower. -/
noncomputable def toAdjoinPowers : F ⟶ adjoinPowers F w hw where
  app n := toAdjoinOdd (w n.unop ^ n.unop)
  naturality m n f := by
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))
    show _ = (powerMap F w hw _).hom.toAlgHom (⟨a, 0⟩ : OddExtension (F.obj m))
    refine Eq.symm ((powerMap_apply F w hw _ ⟨a, 0⟩).trans ?_)
    exact OddExtension.ext rfl
      (show (towerMap F _).hom.toAlgHom 0 * _ = (0 : (F.obj n).obj.carrier) by simp)

variable {F w}

/-- Adjoining the powers preserves pro-zero homology when the torsion below is pro-zero. -/
theorem IsProZero.adjoinPowers {q : ℤ} (hF : IsProZero F q)
    (hT : IsTorsionProZero F w (q - 1)) : IsProZero (adjoinPowers F w hw) q := by
  intro n
  obtain ⟨m₁, h₁, hm₁⟩ := hF n
  obtain ⟨m, h₂, hm⟩ := hT m₁
  refine ⟨m, h₁.trans h₂, fun z hz => ?_⟩
  obtain ⟨hs, hsw⟩ := OddExtension.snd_cycle _ hz
  let z' : (adjoinOdd (w m₁ ^ m₁)).obj.carrier := (powerMap F w hw h₂).hom.toAlgHom z
  have hz' : z' ∈ homogeneousCycles (adjoinOdd (w m₁ ^ m₁)) q := map_mem_cycles _ hz
  have hb : (show OddExtension _ from z').snd ∈ homogeneousBoundaries (F.obj (op m₁)) (q - 1) := by
    rw [show z' = (powerMap F w hw h₂).hom.toAlgHom (show OddExtension _ from z) from rfl,
      powerMap_apply]
    exact hm _ hs hsw
  obtain ⟨a, ha, hza⟩ := OddExtension.exists_cycle_sub_mem_boundaries _ hz' hb
  have hsplit : (towerMap (CommDGAlgCat.adjoinPowers F w hw) (h₁.trans h₂)).hom.toAlgHom z =
      (powerMap F w hw h₁).hom.toAlgHom (z' - (toAdjoinOdd (w m₁ ^ m₁)).hom.toAlgHom a) +
        (toAdjoinOdd (w n ^ n)).hom.toAlgHom ((towerMap F h₁).hom.toAlgHom a) := by
    rw [map_sub, towerMap_trans (CommDGAlgCat.adjoinPowers F w hw) h₁ h₂]
    have : (powerMap F w hw h₁).hom.toAlgHom ((toAdjoinOdd (w m₁ ^ m₁)).hom.toAlgHom a) =
        (toAdjoinOdd (w n ^ n)).hom.toAlgHom ((towerMap F h₁).hom.toAlgHom a) :=
      (congrArg (fun f : F.obj (op m₁) ⟶ adjoinOdd (w n ^ n) => f.hom.toAlgHom a)
        ((toAdjoinPowers F w hw).naturality (homOfLE h₁).op)).symm
    rw [← this]
    exact (sub_add_cancel _ _).symm
  rw [hsplit]
  exact add_mem (map_mem_boundaries _ hza) (map_mem_boundaries _ (hm₁ a ha))

/-- Adjoining the powers raises the top degree of homology by one. -/
theorem cycles_le_boundaries_adjoinPowers {r : ℕ}
    (hF : ∀ n, ∀ q : ℤ, (r : ℤ) < q → homogeneousCycles (F.obj n) q ≤
      homogeneousBoundaries (F.obj n) q) (n : ℕᵒᵖ) (q : ℤ) (hq : ((r + 1 : ℕ) : ℤ) < q) :
    homogeneousCycles ((CommDGAlgCat.adjoinPowers F w hw).obj n) q ≤
      homogeneousBoundaries ((CommDGAlgCat.adjoinPowers F w hw).obj n) q := by
  intro z hz
  obtain ⟨a, ha, hza⟩ := OddExtension.exists_cycle_sub_mem_boundaries _ hz
    (hF n _ (by omega) (OddExtension.snd_cycle _ hz).1)
  rw [← sub_add_cancel z ((toAdjoinOdd _).hom.toAlgHom a)]
  exact add_mem hza (map_mem_boundaries _ (hF n q (by omega) ha))

end adjoinPowers

section koszulStage

variable [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

variable (A) in
/-- A tower under `A`. -/
structure TowerUnder where
  /-- The tower. -/
  tower : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k
  /-- The maps from `A`. -/
  base : (Functor.const ℕᵒᵖ).obj A ⟶ tower

omit [Algebra ℚ k] in
/-- The maps from the base commute with the transition maps. -/
theorem TowerUnder.zeroCyclesMap_base (T : TowerUnder A) (f : zeroCycles A) {n m : ℕ} (h : n ≤ m) :
    zeroCyclesMap (towerMap T.tower h) (zeroCyclesMap (T.base.app (op m)) f) =
      zeroCyclesMap (T.base.app (op n)) f :=
  Subtype.ext (congrArg (fun g : A ⟶ T.tower.obj (op n) => g.hom.toAlgHom f.1)
    ((T.base.naturality (homOfLE h).op).symm.trans (Category.id_comp _)))

/-- The tower of the Koszul algebras of the `n`th powers of a list of cycles of degree zero. -/
noncomputable def koszulStage : List (zeroCycles A) → TowerUnder A
  | [] => ⟨(Functor.const ℕᵒᵖ).obj A, 𝟙 _⟩
  | f :: l =>
    { tower := adjoinPowers (koszulStage l).tower
        (fun n => zeroCyclesMap ((koszulStage l).base.app (op n)) f)
        fun h => (koszulStage l).zeroCyclesMap_base f h
      base := (koszulStage l).base ≫ toAdjoinPowers _ _ _ }

variable (hA : ∀ i : ℤ, i < 0 → ∀ a ∈ A.obj.deg i, a = 0)

include hA in
/-- The stages are connective. -/
theorem koszulStage_eq_zero_of_neg (l : List (zeroCycles A)) (n : ℕᵒᵖ) :
    ∀ i : ℤ, i < 0 → ∀ a ∈ ((koszulStage l).tower.obj n).obj.deg i, a = 0 := by
  induction l with
  | nil => exact hA
  | cons f l ih => exact adjoinOdd_eq_zero_of_neg _ ih

include hA in
/-- `H₀` of the stages is Noetherian. -/
theorem isNoetherianRing_zeroHomology_koszulStage [IsNoetherianRing A.zeroHomology]
    (l : List (zeroCycles A)) (n : ℕᵒᵖ) :
    IsNoetherianRing ((koszulStage l).tower.obj n).zeroHomology := by
  induction l with
  | nil => assumption
  | cons f l ih =>
    exact @isNoetherianRing_zeroHomology_adjoinOdd _ _ _ _ (koszulStage_eq_zero_of_neg hA l n) ih

variable (hH : ∀ q : ℤ, 0 < q → homogeneousCycles A q ≤ homogeneousBoundaries A q)

include hH in
/-- The Koszul algebras of `r` elements have no homology above degree `r`. -/
theorem cycles_le_boundaries_koszulStage (l : List (zeroCycles A)) (n : ℕᵒᵖ) (q : ℤ)
    (hq : (l.length : ℤ) < q) : homogeneousCycles ((koszulStage l).tower.obj n) q ≤
      homogeneousBoundaries ((koszulStage l).tower.obj n) q := by
  induction l generalizing n q with
  | nil => exact hH q (by simpa using hq)
  | cons f l ih =>
    rw [koszulStage]
    exact cycles_le_boundaries_adjoinPowers (F := (koszulStage l).tower) (r := l.length)
      (fun h => (koszulStage l).zeroCyclesMap_base f h) (fun n q hq => ih n q hq) n q hq

include hA hH in
/-- **The Koszul homology of the powers is pro-zero in positive degrees**, for a connective
algebra without higher homology and with Noetherian `H₀`. -/
theorem isProZero_koszulStage [IsNoetherianRing A.zeroHomology] (l : List (zeroCycles A)) :
    ∀ q : ℤ, 0 < q → IsProZero (koszulStage l).tower q := by
  induction l with
  | nil => exact fun q hq n => ⟨n, le_rfl, fun z hz => map_mem_boundaries _ (hH q hq hz)⟩
  | cons f l ih =>
    intro q hq
    rw [koszulStage]
    refine (ih q hq).adjoinPowers (fun h => (koszulStage l).zeroCyclesMap_base f h) ?_
    obtain rfl | hq' := eq_or_lt_of_le (show (1 : ℤ) ≤ q by omega)
    · rw [sub_self]
      exact isTorsionProZero_zero (fun h => TowerUnder.zeroCyclesMap_base _ f h)
        fun n => isNoetherianRing_zeroHomology_koszulStage hA l _
    · exact (ih (q - 1) (by omega)).isTorsionProZero _

end koszulStage

end CommDGAlgCat
