/-
Tests for Deligne's weight filtration.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne.Sanity
import Canon.Lemmas.DeligneWeight.Comparison.LowWeights
import Canon.Lemmas.DeligneWeight.Descent.Contraction
import Canon.Lemmas.DeligneWeight.SheafForm.CochainLaws
import Canon.Lemmas.DeligneWeight.SheafForm.Truncation
import Canon.Lemmas.DeligneWeight.Total.AcyclicBelow
import Canon.Lemmas.DeligneWeight.Total.WeightLE
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.LocallyContractible

/-!
# Tests for Deligne's weight filtration

* The cochains of a hypercovering are a complex with the subcomplexes `W_m`, and the sections of
  Godement's resolution on the variety map to it.
* Cohomological descent: this complex computes the cohomology of the variety, and the classes of
  `W_k` are those that come from `W_(k - i)`.
* The first levels of the hypercovering, with singular cochains and Čech coverings in place of
  sheaves, give the same filtration.  It does not depend on the hypercovering.
* No class of `H^i` has weight above `2 i`.  One of weight less than `i` vanishes on the smooth
  variety `U_0`, so a nonsingular variety has none.
* A class of a projective variety has weight at most `k` exactly when it vanishes on every
  semi-simplicial smooth projective variety over it with at most `i - k` levels.  So its weight is
  at most `i`, and weights are functorial.
* A smooth projective variety is pure.  The projective line has a class of degree and weight two.
* `H¹` of the punctured line, which is not zero, has weight two.
* The triangle of lines in the plane has a class of degree one and weight zero.
-/

namespace ComparisonTheorems.DeligneWeight.FiltrationSanity

open AlgebraicTopology CategoryTheory Module Module.Grassmannian Opposite FurtherNotions

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {i k : ℕ}
  (S : SmoothHypercovering X)

/-! ## The complex of a hypercovering -/

/-- The cochains of a hypercovering are a complex. -/
theorem coboundary_coboundary (v : S.Cochain) : S.coboundary (S.coboundary v) = 0 :=
  S.coboundary_coboundary v

/-- The sections of Godement's resolution on the variety map to it. -/
theorem coboundary_pullback
    (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) :
    S.coboundary (S.pullback i s) =
      S.pullback (i + 1) ((godementCoboundary (constantPresheaf _) (i + 1)).app (op ⊤) s) :=
  S.coboundary_pullback i s

/-- The cochains of weight at most `m` are a subcomplex. -/
theorem coboundary_mem_weightSubcomplex {m : ℤ} {v : S.Cochain} (hv : v ∈ S.weightSubcomplex m) :
    S.coboundary v ∈ S.weightSubcomplex m :=
  SmoothHypercovering.coboundary_mem_weightSubcomplex hv

/-- On the level `p` the cochains with closed coefficients of degree `q` have the weight `q - p`. -/
theorem single_mem_weightSubcomplex_iff {m : ℤ} {p b q : ℕ}
    {t : (godement (S.directImage p q) (b + 1)).obj (op ⊤)} (ht : t ≠ 0)
    (hdt : DerivedSections.coefficientCoboundary (S.directImageCoboundary p) b q t = 0) :
    (Pi.single p (Pi.single b (Pi.single q t)) : S.Cochain) ∈ S.weightSubcomplex m ↔
      (q : ℤ) - p ≤ m := by
  rw [FurtherNotions.DeligneWeight.mem_weightSubcomplex_iff]
  constructor
  · intro h
    by_contra hm
    have h' := (h p b q).1 (by omega)
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same] at h'
    exact ht h'
  · intro hm p' b' q'
    obtain rfl | hp := eq_or_ne p' p
    · obtain rfl | hb := eq_or_ne b' b
      · obtain rfl | hq := eq_or_ne q' q
        · rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
          exact ⟨fun h => by omega, fun _ => hdt⟩
        · rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hq, map_zero]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne hb, Pi.zero_apply, map_zero]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [Pi.single_eq_of_ne hp, Pi.zero_apply, Pi.zero_apply, map_zero]
      exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## Cohomological descent -/

section Descent

open FarTopology.CochainSheaf FurtherNotions.DeligneWeight TopologicalSpace Topology

universe v w

section

variable {r : ℕ} {j : MapLevels r} {hr : 0 + 1 < r} {T : Arrow TopCat.{0}}
  {π : j.obj ⟨0, Nat.lt_of_succ_lt hr⟩ ⟶ T} (hπ : j.face 0 hr 0 ≫ π = j.face 0 hr 1 ≫ π)
  {F : MapFunctor.{v}} {G : MapFunctor.{w}} {n m l : ℤ} {Z : Set (F.obj T).A}

variable (F n m l Z) in
/-- Each class of the total complex comes from an element of `Z`, up to weight `l`. -/
def ComesFrom : Prop :=
  ∀ y ∈ (F.levels j).cech.total.cocycles n m l, ∃ z ∈ Z,
    y - (F.levels j).constHom.total (F.augment hπ z) ∈ (F.levels j).cech.total.coboundaries n m l

/-- Local quasi-isomorphisms respect this. -/
theorem comesFrom_image_iff [∀ p, T2Space (j.obj p).right] [∀ p, ParacompactSpace (j.obj p).right]
    {φ : F.Hom G} (h : ∀ p m, (φ.app (j.obj p)).IsLocalQuasiIso m)
    (hF : ∀ p, (F.obj (j.obj p)).IsBoundedBelow) (hG : ∀ p, (G.obj (j.obj p)).IsBoundedBelow)
    (hl : l ≤ m)
    (hZ : ∀ z ∈ Z, z ∈ (F.obj T).globalComplex.weight n m ∧ (F.obj T).globalComplex.d z = 0) :
    ComesFrom hπ G n m l ((φ.app T).f '' Z) ↔ ComesFrom hπ F n m l Z := by
  have hq : (φ.levels j).cech.total.BijectiveBetween l m :=
    (FilteredLevels.Hom.isQuasiIso_total fun p =>
      LocalComplex.Hom.isQuasiIso_cechHom (h p) (hF p) (hG p)).bijectiveBetween hl
  have e (z : (F.obj T).A) :
      (φ.levels j).cech.total ((F.levels j).constHom.total (F.augment hπ z)) =
        (G.levels j).constHom.total (G.augment hπ ((φ.app T).f z)) := by
    funext ⟨p, hp⟩
    funext b x
    rcases p with _ | p
    · cases b with
      | zero => exact φ.app_map π z
      | succ b => exact map_zero (φ.app _).f
    · cases b with
      | zero => exact map_zero (φ.app _).f
      | succ b => exact map_zero (φ.app _).f
  constructor
  · intro h x hx
    obtain ⟨_, ⟨z, hz, rfl⟩, hy⟩ := h _ ((φ.levels j).cech.total.map_mem_cocycles hx)
    refine ⟨z, hz, hq.mem_coboundaries n _ (sub_mem hx (FilteredComplex.Hom.map_mem_cocycles _
      (FilteredComplex.Hom.map_mem_cocycles _
        (FilteredComplex.mem_cocycles.2 ⟨(hZ z hz).1, by simp [(hZ z hz).2, zero_mem]⟩)))) ?_⟩
    rw [map_sub, e]
    exact hy
  · intro h y hy
    obtain ⟨x, hx, hxy⟩ := hq.exists_lift n y hy
    obtain ⟨z, hz, h'⟩ := h x hx
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    have h'' := add_mem hxy ((φ.levels j).cech.total.map_mem_coboundaries h')
    rwa [map_sub, e, sub_add_sub_cancel] at h''

/-- Cohomologous elements give the same classes. -/
theorem ComesFrom.of_add_d {Z' : Set (F.obj T).A} (h : ComesFrom hπ F n m l Z)
    (hZ : ∀ z ∈ Z, ∃ z' ∈ Z', ∃ w ∈ (F.obj T).globalComplex.weight (n - 1) m,
      z = z' + (F.obj T).globalComplex.d w) : ComesFrom hπ F n m l Z' := by
  intro y hy
  obtain ⟨_, hz, h⟩ := h y hy
  obtain ⟨z, hz', w, hw, rfl⟩ := hZ _ hz
  have h' := FilteredComplex.d_mem_coboundaries (l := l) (FilteredComplex.Hom.map_mem
    (F.levels j).constHom.total (FilteredComplex.Hom.map_mem (F.augment hπ) hw))
  rw [sub_add_cancel, ← FilteredComplex.Hom.map_d, ← FilteredComplex.Hom.map_d] at h'
  have h'' := add_mem h h'
  exact ⟨z, hz', by rwa [map_add, map_add, ← sub_sub, sub_add_cancel] at h''⟩

end

/-- Each class of the first levels comes from a singular cocycle of the variety. -/
theorem exists_sub_mem_coboundaries {H : CompactifiedHypercovering X (i + 1)} {l : ℤ}
    (hl : l ≤ i + 1) (h : ∀ x ∈ (rationalLevels H).total.weight (i + 1) l,
      (rationalLevels H).total.d x = 0 →
        ∃ y ∈ (rationalLevels H).total.weight i l, (rationalLevels H).total.d y = x)
    {y : (rationalLevels H).total} (hy : y ∈ (rationalLevels H).total.cocycles i (i + 1) l) :
    ∃ a : singularCochain M ℚ i, singularCoboundary ℚ M ℚ i a = 0 ∧
      y - cochainEquiv H (H.pullback i a) ∈ (rationalLevels H).total.coboundaries i (i + 1) l := by
  obtain ⟨y', hy', h⟩ := h _ hy.2 (FilteredComplex.d_d _ _)
  obtain ⟨v, hv⟩ := (cochainEquiv H).surjective (y - y')
  have hvi : degreePart H i v = v := by
    refine ((cochainEquiv_mem_weight_iff (m := i + 1)).1 ?_).2
    rw [hv]
    exact sub_mem hy.1 (FilteredComplex.weight_le hl hy')
  have hdv : H.coboundary v = 0 := by
    refine (cochainEquiv H).injective ((cochainEquiv_coboundary v).trans ?_)
    rw [hv]
    exact ((map_sub (rationalLevels H).total.d y y').trans (sub_eq_zero.2 h.symm)).trans
      (map_zero (cochainEquiv H)).symm
  obtain ⟨a, ha, u, hu⟩ := H.exists_sub_pullback_eq (Nat.lt_succ_self i) hdv fun p b q x h =>
    degreePart_eq_self_iff.1 hvi p b q x (by omega)
  refine ⟨a, ha, FilteredComplex.mem_coboundaries.2 ⟨cochainEquiv H (degreePart H (i - 1) u),
    cochainEquiv_mem_weight_iff.2 ⟨degreePart_mem_truncation_of_lt (by omega) u,
      degreePart_degreePart u⟩, ?_⟩⟩
  have h₀ : H.coboundary (degreePart H (i - 1) u) = v - H.pullback i a := by
    rw [coboundary_degreePart_sub_one, ← hu]
    exact (map_sub (degreePart H i) v (H.pullback i a)).trans
      (congrArg₂ (· - ·) hvi (degreePart_pullback i a))
  have h₁ : (rationalLevels H).total.d (cochainEquiv H (degreePart H (i - 1) u)) =
      y - y' - cochainEquiv H (H.pullback i a) :=
    (cochainEquiv_coboundary _).symm.trans ((congrArg (cochainEquiv H) h₀).trans
      ((map_sub (cochainEquiv H) v (H.pullback i a)).trans (congrArg (· - _) hv)))
  rw [h₁, sub_right_comm y y', sub_sub_cancel]
  exact hy'

/-- The pull-back of a singular cochain to the first levels. -/
theorem cochainEquiv_pullback_truncate (a : singularCochain M ℚ i) :
    cochainEquiv (S.truncate (i + 1)) ((S.truncate (i + 1)).pullback i a) =
      ((singularFunctor ℚ).levels (inclusions S (i + 2))).constHom.total
        ((singularFunctor ℚ).augment (face_toBaseMap S i)
          (Pi.single i a : ∀ q, singularCochain M ℚ q)) := by
  refine (cochainEquiv_pullback _).trans ?_
  funext ⟨p, hp⟩
  cases p with
  | zero =>
    refine (Pi.single_eq_same (0 : Fin (i + 2)) _).trans (congrArg (LocalComplex.cechConst _)
      (funext fun q => (Pi.apply_single (fun q (a : singularCochain M ℚ q) =>
        singularCochainMap ℤ ℚ q (S.truncate (i + 1)).openPartMap a)
          (fun q => map_zero _) i a q).symm))
  | succ p =>
    exact (Pi.single_eq_of_ne (by simp) _).trans (map_zero (LocalComplex.cechConst _)).symm

/-- The cochains of total degree `n`. -/
noncomputable def ofDegree (n : ℤ) : Submodule ℚ S.Cochain where
  carrier := {v | ∀ p b q : ℕ, (p : ℤ) + b + q ≠ n → v p b q = 0}
  zero_mem' := Set.mem_ofPred.2 fun _ _ _ _ => rfl
  add_mem' hv hw := Set.mem_ofPred.2 fun p b q h =>
    (congrArg₂ (· + ·) (Set.mem_ofPred.1 hv p b q h) (Set.mem_ofPred.1 hw p b q h)).trans
      (add_zero 0)
  smul_mem' c _ hv := Set.mem_ofPred.2 fun p b q h =>
    (congrArg (c • ·) (Set.mem_ofPred.1 hv p b q h)).trans (smul_zero c)

section

variable {S}

theorem mem_ofDegree {n : ℤ} {v : S.Cochain} :
    v ∈ ofDegree S n ↔ ∀ p b q : ℕ, (p : ℤ) + b + q ≠ n → v p b q = 0 :=
  Iff.rfl

/-- The part of degree `n` of a cochain. -/
noncomputable def part (n : ℤ) (v : S.Cochain) : S.Cochain := fun p b q =>
  if (p : ℤ) + b + q = n then v p b q else 0

theorem part_mem_ofDegree (n : ℤ) (v : S.Cochain) : part n v ∈ ofDegree S n :=
  mem_ofDegree.2 fun _ _ _ h => if_neg h

theorem part_eq_self {n : ℤ} {v : S.Cochain} (hv : v ∈ ofDegree S n) : part n v = v := by
  funext p b q
  by_cases h : (p : ℤ) + b + q = n
  · exact if_pos h
  · exact (if_neg h).trans (mem_ofDegree.1 hv p b q h).symm

theorem part_add (n : ℤ) (v w : S.Cochain) : part n (v + w) = part n v + part n w := by
  funext p b q
  by_cases h : (p : ℤ) + b + q = n
  · simp only [part, Pi.add_apply, if_pos h]
  · simp only [part, Pi.add_apply, if_neg h, add_zero]

theorem toTotal_part (r : ℕ) (m n : ℤ) (v : S.Cochain) :
    toTotal S r m (part n v) = if m = n then toTotal S r m v else 0 := by
  split_ifs with h
  · rw [← sub_eq_zero, ← map_sub, toTotal_eq_zero_iff]
    exact fun p _ b q hn => sub_eq_zero.2 (if_pos (hn.trans h))
  · exact toTotal_eq_zero_iff.2 fun p _ b q hn => if_neg (hn ▸ h)

/-- The coboundary of the part of one degree is the part of the next degree. -/
theorem coboundary_part (n : ℤ) (v : S.Cochain) :
    S.coboundary (part (n - 1) v) = part n (S.coboundary v) := by
  funext p b q
  refine sub_eq_zero.1 (toTotal_eq_zero_iff
    (v := S.coboundary (part (n - 1) v) - part n (S.coboundary v)).1 ?_ p p.lt_succ_self b q rfl)
  rw [map_sub, SmoothHypercovering.toTotal_coboundary, toTotal_part, toTotal_part,
    SmoothHypercovering.toTotal_coboundary]
  by_cases h : (p : ℤ) + b + q = n
  · rw [if_pos (by rw [h]), if_pos h, sub_self]
  · rw [if_neg (by omega), if_neg h, map_zero, sub_self]

theorem part_mem_weightSubcomplex {m n : ℤ} {v : S.Cochain} (hv : v ∈ S.weightSubcomplex m) :
    part n v ∈ S.weightSubcomplex m := by
  refine mem_weightSubcomplex_iff.2 fun p b q => ?_
  by_cases h : (p : ℤ) + b + q = n
  · rw [part, if_pos h]
    exact mem_weightSubcomplex_iff.1 hv p b q
  · rw [part, if_neg h, map_zero]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- A coboundary of degree `i` is that of a cochain of degree `i - 1`. -/
theorem mem_map_coboundary {v : S.Cochain} (hv : v ∈ ofDegree S i)
    (h : v ∈ LinearMap.range S.coboundary) : v ∈ (ofDegree S (i - 1)).map S.coboundary := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨part (i - 1) y, part_mem_ofDegree _ _, (coboundary_part _ _).trans (part_eq_self hv)⟩

end

/-- A cochain of degree `i` is a coboundary if it is one up to a low weight. -/
theorem mem_range_coboundary_of_mem {l : ℤ} (hl : l ≤ -(i + 2)) {x : S.Cochain}
    (hx : ∀ p b q, p + b + q ≠ i → x p b q = 0)
    (h : x ∈ S.weightSubcomplex l ⊔ LinearMap.range S.coboundary) :
    x ∈ LinearMap.range S.coboundary := by
  obtain ⟨w, hw, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  have h₀ : part (i : ℤ) w = 0 := by
    funext p b q
    by_cases hn : (p : ℤ) + b + q = i
    · exact (if_pos hn).trans ((mem_weightSubcomplex_iff.1 hw p b q).1 (by omega))
    · exact if_neg hn
  refine ⟨part (i - 1) y, ?_⟩
  rw [coboundary_part, ← zero_add (part (i : ℤ) _), ← h₀, ← part_add]
  exact part_eq_self (mem_ofDegree.2 fun p b q hn => hx p b q (by omega))

/-- **Cohomological descent**: each cocycle of degree `i` is cohomologous to one of `X`. -/
theorem exists_sub_pullback_mem_range {v : S.Cochain} (hv : ∀ p b q, p + b + q ≠ i → v p b q = 0)
    (hdv : S.coboundary v = 0) :
    ∃ s, (godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s = 0 ∧
      v - S.pullback i s ∈ LinearMap.range S.coboundary := by
  obtain ⟨k, hk⟩ := FilteredLevels.isAcyclicBelow_total (K := rationalLevels (S.truncate (i + 1)))
    fun p => LocalComplex.isAcyclicBelow_singular (S.inclusion p).hom.continuous
  obtain ⟨l, hlk, hl'⟩ : ∃ l ≤ k, l ≤ -(i + 2 : ℤ) := ⟨_, min_le_left _ _, min_le_right _ _⟩
  have hl : l ≤ (i : ℤ) + 1 := by omega
  let Z : Set (nearFunctor.obj (toPoint M)).A :=
    Pi.single (M := fun q => singularCochain M ℚ q) i '' singularCocyclesB ℚ M ℚ i
  let Z' : Set (sectionsFunctor.obj (toPoint M)).A := sectionFamily ''
    {s | (godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s = 0}
  have hZ : ∀ z ∈ Z, z ∈ (nearFunctor.obj (toPoint M)).globalComplex.weight i (i + 1) ∧
      (nearFunctor.obj (toPoint M)).globalComplex.d z = 0 := by
    rintro z ⟨a, ha, rfl⟩
    exact ⟨single_mem_nearFunctor (toPoint M) a,
      (singularD_single a).trans ((congrArg (Pi.single (i + 1)) ha).trans (Pi.single_zero _))⟩
  have hZ' : ∀ z ∈ Z', z ∈ (sectionsFunctor.obj (toPoint M)).globalComplex.weight i (i + 1) ∧
      (sectionsFunctor.obj (toPoint M)).globalComplex.d z = 0 := by
    rintro z ⟨s, hs, rfl⟩
    refine ⟨LocalComplex.mem_truncate_of_lt (mem_globalSections_zero_iff.2 fun q hq =>
      Pi.single_eq_of_ne (mod_cast hq) _) (by omega), ?_⟩
    funext q
    rcases q with _ | q
    · rfl
    · refine (apply_sectionFamily (fun q => (derivedImageCoboundary (toPoint M) q).app (op ⊤))
        (fun q => map_zero _) s q).trans ?_
      exact (congrArg (fun t => Pi.single i t q) (Set.mem_ofPred.1 hs)).trans
        (congrFun (Pi.single_zero i) q)
  have h₁ : ComesFrom (face_toBaseMap S i) (singularFunctor ℚ) i (i + 1) l
      ((nearToSingular.app (toPoint M)).f '' Z) := fun y hy => by
    obtain ⟨a, ha, h⟩ := exists_sub_mem_coboundaries (H := S.truncate (i + 1)) hl
      (fun x hx hdx => by simpa using hk l hlk (i + 1) x hx hdx) hy
    rw [cochainEquiv_pullback_truncate] at h
    exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, h⟩
  have h₂ := (comesFrom_image_iff (face_toBaseMap S i) (φ := nearToSingular)
    (fun p => isLocalQuasiIso_nearToSingular _) (fun _ => isBoundedBelow_nearFunctor _)
      (fun _ => isBoundedBelow_singularFunctor _) hl hZ).1 h₁
  have h₃ := (comesFrom_image_iff (face_toBaseMap S i) (φ := nearToCochain)
    (fun p => by
      have : MetrizableSpace ((inclusions S (i + 2)).obj p).left := metrizableSpace_openPart S p
      refine isLocalQuasiIso_nearToCochain _ fun V => ?_
      have : MetrizableSpace V := IsEmbedding.subtypeVal.metrizableSpace
      let := metrizableSpaceMetric V
      infer_instance) (fun _ => isBoundedBelow_nearFunctor _)
      (fun _ => isBoundedBelow_cochainFunctor _) hl hZ).2 h₂
  have h₄ : ComesFrom (face_toBaseMap S i) cochainFunctor i (i + 1) l
      ((constantsToCochains.app (toPoint M)).f '' Z') := by
    refine h₃.of_add_d _ ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨s, u, hs, hu, h'⟩ := exists_eq_constantGerms_add_sectionsD X.locallyContractibleSpace
      (x := ofSingular i a) (n := i) (fun b q hbq => single_single_of_add_ne (by rwa [zero_add]) _)
      (by rw [sectionsD_top, coboundary_ofSingular, mem_singularCocycles_iff.1 ha, map_zero])
    refine ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, u, LocalComplex.mem_truncate_of_lt
      (fun b q => ⟨fun h => hu b q (by omega), fun x _ => by
        rw [stalkTruncation_coarseSteps_of_nonneg le_rfl]
        trivial⟩) (by omega), ?_⟩
    refine (familyGerms_single a).trans (h'.trans ?_)
    rw [constantsToCochains_sectionFamily, sectionsD_top]
    rfl
  have h₅ := (comesFrom_image_iff (face_toBaseMap S i) (φ := constantsToCochains)
    (fun p => isLocalQuasiIso_constantsToCochains (locallyContractibleSpace_openPart S p))
      (fun _ => isBoundedBelow_sectionsFunctor _) (fun _ => isBoundedBelow_cochainFunctor _) hl
        hZ').1 h₄
  have h₆ := (comesFrom_image_iff (face_toBaseMap S i) (φ := sectionsToDerived)
    (fun p => isLocalQuasiIso_sectionsToDerived _)
      (fun _ => isBoundedBelow_sectionsFunctor _) (fun _ => isBoundedBelow_derivedFunctor _) hl
        hZ').2 h₅
  have hq : (derivedFunctor.levels (inclusions S (i + 2))).constHom.total.IsQuasiIso :=
    FilteredLevels.Hom.isQuasiIso_total fun p =>
      (isFine_derivedSections (derivedImageCoboundary_comp _) canonicalSteps).isQuasiIso_constHom
        (isBoundedBelow_derivedFunctor _)
  have hc {x : S.Cochain} (hx : S.coboundary x = 0) :
      toTotal S (i + 2) i x ∈ (derivedLevels S (i + 2)).total.cocycles i (i + 1) l := by
    refine FilteredComplex.mem_cocycles.2 ⟨toTotal_mem_iff.2 fun p _ b q hn =>
      ⟨fun h => by omega, fun h => by omega⟩, ?_⟩
    rw [total_d_toTotal, hx, map_zero]
    exact zero_mem _
  obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, h⟩ := h₆ _ (FilteredComplex.Hom.map_mem_cocycles
    (derivedFunctor.levels (inclusions S (i + 2))).constHom.total (hc hdv))
  have e : derivedFunctor.augment (face_toBaseMap S i)
      ((sectionsToDerived.app (toPoint M)).f (sectionFamily s)) =
        toTotal S (i + 2) i (S.pullback i s) := by
    rw [toTotal_pullback]
    funext ⟨p, hp⟩
    cases p with
    | zero =>
      refine ((sectionsToDerived.app_map (toBaseMap S i) (sectionFamily s)).symm).trans ?_
      exact congrArg (Pi.single 0) (funext fun q => apply_sectionFamily
        (fun q t => (toDiscontinuous (S.directImage 0 q)).app (op ⊤)
          (pullSection (derivedImageMap (toBaseMap S i)) 0 q t))
        (fun q => (congrArg _ (map_zero _)).trans (map_zero _)) s q)
    | succ p => rfl
  rw [e, ← map_sub, ← map_sub] at h
  have hx (p b q : ℕ) (hn : p + b + q ≠ i) : (v - S.pullback i s) p b q = 0 :=
    (congrArg₂ (· - ·) (hv p b q hn) (pullback_eq_zero S (.inl hn) s)).trans (sub_zero 0)
  refine ⟨s, hs, mem_range_coboundary_of_mem S hl' hx ((mem_sup_range_coboundary_iff hx).2
    ⟨i + 1, (hq.bijectiveBetween hl).mem_coboundaries i _ (hc ?_) h⟩)⟩
  rw [map_sub, hdv, S.coboundary_pullback, Set.mem_ofPred.1 hs, map_zero, sub_zero]

/-- Only the class zero of `X` becomes a coboundary. -/
theorem singularClasses_comap_range :
    singularClasses ((LinearMap.range S.coboundary).comap (S.pullback i)) = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨s, hs', hs, v, h⟩ := (mem_singularClasses_iff a).1 hc
  let H := S.truncate (i + 1)
  obtain ⟨l, hl⟩ := FilteredLevels.isAcyclicBelow_total (K := rationalLevels H)
    fun p => LocalComplex.isAcyclicBelow_singular (S.inclusion p).hom.continuous
  obtain ⟨m', h₁⟩ := (hasWeight_singular_iff S a.2).2 ((hasWeight_iff_of_eq S h).2
    ((hasWeight_constant_iff S hs (m := l)).2 (Submodule.mem_sup_right hs')))
  rw [← cochainEquiv_pullback_truncate] at h₁
  obtain ⟨y, -, h₂⟩ := (FilteredComplex.mem_coboundaries (K := (rationalLevels H).total)).1 h₁
  have hd : (rationalLevels H).total.d (cochainEquiv H (H.pullback i a.1)) = 0 := by
    refine (cochainEquiv_coboundary _).symm.trans ?_
    rw [H.coboundary_pullback, mem_singularCocycles_iff.1 a.2, map_zero, map_zero]
  obtain ⟨y', -, h₃⟩ := hl l le_rfl i _ h₂ (by rw [map_sub, FilteredComplex.d_d, hd, sub_zero])
  obtain ⟨u, hu⟩ := (cochainEquiv H).surjective (y + y')
  refine (Submodule.mem_bot ℚ).2 ((Submodule.Quotient.mk_eq_zero _).2
    (H.mem_coboundaries_of_pullback_eq (Nat.lt_succ_self i) a.2 (u := u)
      ((cochainEquiv _).injective ?_)))
  refine Eq.trans ?_ (cochainEquiv_coboundary u).symm
  rw [hu]
  refine Eq.trans ?_ (map_add (rationalLevels H).total.d y y').symm
  rw [h₃, add_sub_cancel]
  rfl

/-- The cocycles of total degree `i`. -/
noncomputable abbrev cocycles (i : ℕ) : Submodule ℚ S.Cochain :=
  LinearMap.ker S.coboundary ⊓ ofDegree S i

/-- The cohomology `H^i(K)` of the total complex `K` of a hypercovering. -/
abbrev Cohomology (i : ℕ) : Type :=
  cocycles S i ⧸ ((ofDegree S (i - 1)).map S.coboundary).submoduleOf (cocycles S i)

/-- A singular cocycle and a cocycle of the constant sheaf `ℚ` have the same class. -/
def SameClass (a : singularCocyclesB ℚ M ℚ i)
    (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) : Prop :=
  (godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s = 0 ∧
    ofSingular i (a : singularCochain M ℚ i) - ofConstant i s ∈
      LinearMap.range (DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)))

/-- Each cocycle of the constant sheaf has the class of a singular cocycle. -/
theorem exists_sameClass [MetrizableSpace M]
    {s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)}
    (hs : (godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s = 0) :
    ∃ a, SameClass a s := by
  have hd : (sectionsFunctor.obj (toPoint M)).d (sectionFamily s) = 0 := by
    funext q
    rcases q with _ | q
    · rfl
    · refine (apply_sectionFamily (fun q => (derivedImageCoboundary (toPoint M) q).app (op ⊤))
        (fun q => map_zero _) s q).trans ?_
      exact (congrArg (fun t => Pi.single i t q) hs).trans (congrFun (Pi.single_zero i) q)
  have hm : (constantsToCochains.app (toPoint M)).f
      ((sectionsFunctor.obj (toPoint M)).d (sectionFamily s)) =
        (cochainFunctor.obj (toPoint M)).d
          ((constantsToCochains.app (toPoint M)).f (sectionFamily s)) := by
    first
    | exact (constantsToCochains.app (toPoint M)).map_d _
    | exact (constantsToCochains.app (toPoint M)).2 _
    | exact ((constantsToCochains.app (toPoint M)).2 _).symm
    | exact (constantsToCochains.app (toPoint M)).3 _
    | exact ((constantsToCochains.app (toPoint M)).3 _).symm
  rw [hd, map_zero, constantsToCochains_sectionFamily] at hm
  have hp (V : Opens M) : ParacompactSpace V := by
    let := TopologicalSpace.metrizableSpaceMetric M
    exact Metric.instParacompactSpace
  obtain ⟨c, u, hc, -, h⟩ := exists_eq_germs_add_sectionsD (X := TopCat.of M) (W := ⊤) (n := i)
    (x := ofConstant i s) hp
    (fun b q hbq => single_single_of_add_ne (by rwa [add_zero]) _)
    (by rw [sectionsD_top]; exact hm.symm)
  let f : C(M, (⊤ : Opens M)) := ⟨fun x => ⟨x, trivial⟩, by fun_prop⟩
  refine ⟨⟨singularCochainMap ℚ ℚ i f c, ?_⟩, hs, -u, ?_⟩
  · refine (singularCochainMap_singularCoboundary ℚ ℚ i f c).symm.trans ?_
    rw [hc, map_zero]
  · rw [map_neg, ← sectionsD_top, h, eq_sub_iff_add_eq, neg_add_cancel_comm_assoc]
    rfl

/-- The cocycle of the constant sheaf that belongs to a coboundary gives a coboundary. -/
theorem SameClass.pullback_mem_range {a : singularCocyclesB ℚ M ℚ i} {s} (h : SameClass a s)
    (ha : (Submodule.Quotient.mk a : singularCohomologyB ℚ M ℚ i) = 0) :
    S.pullback i s ∈ LinearMap.range S.coboundary := by
  obtain ⟨w, hw⟩ : ∃ w, DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) w =
      ofConstant i s := by
    obtain ⟨-, v, hv⟩ := h
    have ha := singularCohomologyB.mk_eq_zero_iff.1 ha
    cases i with
    | zero =>
      rw [mem_singularCoboundaries_zero_iff.1 ha, map_zero, zero_sub] at hv
      exact ⟨-v, by rw [map_neg, hv, neg_neg]⟩
    | succ i =>
      obtain ⟨c, hc⟩ := mem_singularCoboundaries_succ_iff.1 ha
      exact ⟨ofSingular i c - v, by rw [map_sub, coboundary_ofSingular, hc, hv, sub_sub_cancel]⟩
  have h₀ : ofSingular i (0 : singularCochain M ℚ i) = ofConstant i s +
      DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) (-w) := by
    rw [map_zero, map_neg, hw, add_neg_cancel]
  refine mem_range_coboundary_of_mem S le_rfl (fun p b q hn => pullback_eq_zero S (.inl hn) s)
    ((hasWeight_constant_iff S h.1).1 ((hasWeight_iff_of_eq S h₀).1
      ((hasWeight_singular_iff S (zero_mem (singularCocyclesB ℚ M ℚ i))).1 ⟨i + 1, ?_⟩)))
  rw [← cochainEquiv_pullback_truncate, map_zero, map_zero]
  exact zero_mem ((rationalLevels (S.truncate (i + 1))).total.coboundaries i _ _)

/-- **Deligne's definition.**  By cohomological descent `H^i(X; ℚ)` is the cohomology of the total
complex `K`, and `W_k` is the image of the cohomology of `W_(k - i) K`. -/
theorem exists_equiv_cohomology : ∃ e : singularCohomologyB ℚ M ℚ i ≃ₗ[ℚ] Cohomology S i,
    (∀ (a : singularCocyclesB ℚ M ℚ i) (v : cocycles S i),
      e (Submodule.Quotient.mk a) = Submodule.Quotient.mk v ↔
        ∃ s, SameClass a s ∧ v - S.pullback i s ∈ LinearMap.range S.coboundary) ∧
    ∀ k : ℕ, (S.weightFiltration i k).map e.toLinearMap =
      ((S.weightSubcomplex (k - i)).submoduleOf (cocycles S i)).map (Submodule.mkQ _) := by
  have := X.metrizableSpace
  let δ := ((godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤)).hom
  let G : Submodule ℚ (singularCocyclesB ℚ M ℚ i ×
      (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤)) :=
    LinearMap.ker (δ ∘ₗ LinearMap.snd ℚ _ _) ⊓
      (LinearMap.range (DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)))).comap
        (ofSingular i ∘ₗ Submodule.subtype _ ∘ₗ LinearMap.fst ℚ _ _ -
          ofConstant i ∘ₗ LinearMap.snd ℚ _ _)
  have hG (x) : x ∈ G ↔ SameClass x.1 x.2 := Iff.rfl
  let g : G →ₗ[ℚ] cocycles S i := (S.pullback i ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ G.subtype).codRestrict _
    fun x => ⟨(S.coboundary_pullback i x.1.2).trans
      ((congrArg (S.pullback (i + 1)) ((hG x.1).1 x.2).1).trans (map_zero _)),
      mem_ofDegree.2 fun p b q h => pullback_eq_zero S (.inl (by omega)) _⟩
  let f : G →ₗ[ℚ] singularCohomologyB ℚ M ℚ i × Cohomology S i :=
    (Submodule.mkQ _ ∘ₗ LinearMap.fst ℚ _ _ ∘ₗ G.subtype).prod (Submodule.mkQ _ ∘ₗ g)
  have hmk {v w : cocycles S i} (h : (v : S.Cochain) - w ∈ LinearMap.range S.coboundary) :
      (Submodule.Quotient.mk v : Cohomology S i) = Submodule.Quotient.mk w :=
    (Submodule.Quotient.eq _).2 (mem_map_coboundary (v - w).2.2 h)
  have hex (a : singularCocyclesB ℚ M ℚ i) : ∃ s, SameClass a s := by
    obtain ⟨s, v, hs, h⟩ := exists_ofSingular_eq X.locallyContractibleSpace a.2
    exact ⟨s, hs, v, by rw [h, add_sub_cancel_left]⟩
  have hf₁ : Function.Surjective (Prod.fst ∘ f) := fun c => by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨s, h⟩ := hex a
    exact ⟨⟨(a, s), h⟩, rfl⟩
  have hf₂ : Function.Surjective (Prod.snd ∘ f) := fun d => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ d
    obtain ⟨s, hs, h⟩ := exists_sub_pullback_mem_range (i := i) S
      (fun p b q h => mem_ofDegree.1 v.2.2 p b q (by omega)) v.2.1
    obtain ⟨a, ha⟩ := exists_sameClass hs
    exact ⟨⟨(a, s), ha⟩, (hmk h).symm⟩
  have hf (x : G) : (f x).1 = 0 ↔ (f x).2 = 0 := by
    refine ⟨fun h => (Submodule.Quotient.mk_eq_zero _).2
      (mem_map_coboundary (g x).2.2 (((hG _).1 x.2).pullback_mem_range S h)), fun h => ?_⟩
    obtain ⟨y, -, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨hs, v, hv⟩ := (hG _).1 x.2
    refine (Submodule.mem_bot ℚ).1 ?_
    rw [← singularClasses_comap_range S]
    exact (mem_singularClasses_iff x.1.1).2 ⟨x.1.2, ⟨y, hy⟩, hs, v, by rw [hv, add_sub_cancel]⟩
  obtain ⟨e, he⟩ := LinearMap.exists_linearEquiv_eq_graph hf₁ hf₂ fun x y => by
    rw [← sub_eq_zero, ← sub_eq_zero (a := (f x).2), ← Prod.fst_sub, ← Prod.snd_sub, ← map_sub, hf]
  have he' (x : G) : e (f x).1 = (f x).2 :=
    ((LinearMap.mem_graph_iff _ _).1 (he ▸ LinearMap.mem_range_self f x)).symm
  have h₁ (a : singularCocyclesB ℚ M ℚ i) (v : cocycles S i) :
      e (Submodule.Quotient.mk a) = Submodule.Quotient.mk v ↔
        ∃ s, SameClass a s ∧ v - S.pullback i s ∈ LinearMap.range S.coboundary := by
    constructor
    · intro h
      obtain ⟨s, hs⟩ := hex a
      obtain ⟨y, -, hy⟩ := (Submodule.Quotient.eq _).1 (h.symm.trans (he' ⟨(a, s), hs⟩))
      exact ⟨s, hs, y, hy⟩
    · rintro ⟨s, hs, h⟩
      exact (he' ⟨(a, s), hs⟩).trans (hmk h).symm
  refine ⟨e, h₁, fun k => le_antisymm ?_ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨s, hs', hs, v, h⟩ := (mem_singularClasses_iff a).1 hc
    obtain ⟨w, hw, _, ⟨y, rfl⟩, hwy⟩ := Submodule.mem_sup.1 hs'
    have hp : part i w + S.coboundary (part (i - 1) y) = S.pullback i s := by
      rw [coboundary_part, ← part_add, hwy]
      exact part_eq_self (mem_ofDegree.2 fun p b q h => pullback_eq_zero S (.inl (by omega)) _)
    have hd : S.coboundary (part i w) = 0 := by
      rw [eq_sub_of_add_eq hp, map_sub, S.coboundary_coboundary, S.coboundary_pullback, hs,
        map_zero, sub_zero]
    refine ⟨⟨part i w, hd, part_mem_ofDegree _ _⟩, part_mem_weightSubcomplex hw,
      ((h₁ a _).2 ⟨s, ⟨hs, v, by rw [h, add_sub_cancel_left]⟩, -part (i - 1) y, ?_⟩).symm⟩
    rw [map_neg, ← hp, sub_add_cancel_left]
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (e.symm (Submodule.Quotient.mk v))
    have ha' : e (Submodule.Quotient.mk a) = Submodule.Quotient.mk v :=
      (congrArg e ha).trans (e.apply_symm_apply _)
    obtain ⟨s, ⟨hs, u, hu⟩, h⟩ := (h₁ a v).1 ha'
    refine ⟨_, (mem_singularClasses_iff a).2 ⟨s, ?_, hs, u, by rw [hu, add_sub_cancel]⟩, ha'⟩
    rw [Submodule.mem_comap, ← sub_sub_cancel (v : S.Cochain) (S.pullback i s)]
    exact sub_mem (Submodule.mem_sup_left hv) (Submodule.mem_sup_right h)

end Descent

/-! ## The filtration with singular cochains -/

/-- The levels `0, …, i + 1` give the same filtration, with singular cochains and Čech coverings. -/
theorem weightFiltration_truncate :
    (S.truncate (i + 1)).weightFiltration = S.weightFiltration i :=
  FurtherNotions.DeligneWeight.weightFiltration_truncate S

/-- It is the filtration that the library has, the intersection of those of all hypercoverings. -/
theorem weightFiltration_eq : S.weightFiltration i k = weightFiltration M X i k := by
  rw [← weightFiltration_truncate]
  exact le_antisymm (le_iInf fun H => (FurtherNotions.DeligneWeight.weightLE_eq _ H k).le)
    (iInf_le _ (S.truncate (i + 1)))

/-- All hypercoverings give the same filtration. -/
theorem weightFiltration_eq_weightFiltration (S' : SmoothHypercovering X) :
    S.weightFiltration i k = S'.weightFiltration i k :=
  (weightFiltration_eq S).trans (weightFiltration_eq S').symm

/-! ## Bounds for the weights -/

/-- No class of `H^i` has weight above `2 i`. -/
theorem weightFiltration_of_two_mul_le (h : 2 * i ≤ k) : S.weightFiltration i k = ⊤ :=
  (weightFiltration_eq S).trans (DeligneWeightSanity.weightFiltration_of_two_mul_le X h)

/-- A class of weight less than its degree vanishes on the smooth variety `U_0`. -/
theorem map_augmentation_eq_zero {c : singularCohomologyB ℚ M ℚ i}
    (hc : c ∈ S.weightFiltration i k) (h : k < i) :
    singularCohomologyB.map ℚ ℚ i (S.augmentation 0).hom c = 0 :=
  DeligneWeightSanity.map_openPartMap_eq_zero (weightFiltration_eq S ▸ hc) h (S.truncate (i + 1))

/-- **The weights of `H^i` of a nonsingular variety are at least `i`.**  The variety is given with a
smooth compactification `P`, which maps to the one-point compactification. -/
theorem weightFiltration_of_nonsingular {P : SmoothProjectiveVariety} (ε : C(P.points, OnePoint M))
    (hε : X.IsRegularOver ε) (hD : IsNormalCrossing (ε ⁻¹' {OnePoint.infty}))
    (hsurj : ∀ x : M, ∃ y, ε y = x) (hinj : ∀ y y', ε y = ε y' → ε y ≠ OnePoint.infty → y = y')
    (h : k < i) : S.weightFiltration i k = ⊥ :=
  (weightFiltration_eq S).trans
    (DeligneWeightSanity.weightFiltration_of_nonsingular ε hε hD hsurj hinj h)

/-! ## Projective varieties -/

section Projective

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {hZ : IsZariskiClosedPair Z}

/-- A class of a projective variety `Z` has weight at most `k` exactly when it vanishes on every
semi-simplicial smooth projective variety over `Z` with at most `i - k` levels. -/
theorem mem_weightFiltration_ofPair_iff (S : SmoothHypercovering (ComplexVariety.ofPair hZ))
    {c : singularCohomologyB ℚ Z ℚ i} : c ∈ S.weightFiltration i k ↔
      ∀ r ≤ i - k, ∀ D : SmoothTruncation Z r,
        singularCohomologyB.map ℚ ℚ i D.realisationMap c = 0 := by
  rw [weightFiltration_eq]
  exact DeligneWeightSanity.mem_weightFiltration_ofPair_iff hZ

/-- The weights of `H^i` of a projective variety are at most `i`. -/
theorem weightFiltration_ofPair_of_le (S : SmoothHypercovering (ComplexVariety.ofPair hZ))
    (h : i ≤ k) : S.weightFiltration i k = ⊤ :=
  (weightFiltration_eq S).trans (DeligneWeightSanity.weightFiltration_ofPair_of_le hZ h)

/-- Weights are functorial. -/
theorem map_weightFiltration_le {V' : Type} [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V'] {a' b' : ℕ} {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')}
    {hZ' : IsZariskiClosedPair Z'} (g : C(Z, Z')) (hg : IsRegularPairMap Z Z' g)
    (S : SmoothHypercovering (ComplexVariety.ofPair hZ))
    (S' : SmoothHypercovering (ComplexVariety.ofPair hZ')) :
    (S'.weightFiltration i k).map (singularCohomologyB.map ℚ ℚ i g) ≤ S.weightFiltration i k := by
  rw [weightFiltration_eq, weightFiltration_eq]
  exact DeligneWeightSanity.map_weightFiltration_le g hg hZ hZ' i k

end Projective

/-- A smooth projective variety is pure. -/
theorem weightFiltration_smooth {Y : SmoothProjectiveVariety}
    (S : SmoothHypercovering (ComplexVariety.ofPair Y.isZariskiClosed)) (h : k < i) :
    S.weightFiltration i k = ⊥ :=
  (weightFiltration_eq S).trans (DeligneWeightSanity.weightFiltration_smooth Y h)

/-! ## Examples -/

/-- The projective line has a class of degree and weight two. -/
theorem weightFiltration_projectiveLine (S : SmoothHypercovering
    (ComplexVariety.ofPair CompactifiedHypercovering.projectiveLine.isZariskiClosed)) :
    S.weightFiltration 2 1 = ⊥ ∧ S.weightFiltration 2 2 ≠ ⊥ := by
  rw [weightFiltration_eq, weightFiltration_eq]
  exact DeligneWeightSanity.weightFiltration_projectiveLine

/-- `H¹` of the punctured line, which is not zero, has weight two. -/
theorem weightFiltration_puncturedLine (S : SmoothHypercovering ComplexVariety.puncturedLine) :
    S.weightFiltration 1 1 = ⊥ ∧ S.weightFiltration 1 2 = ⊤ := by
  rw [weightFiltration_eq, weightFiltration_eq]
  exact DeligneWeightSanity.weightFiltration_puncturedLine

/-- The punctured line has a smooth hypercovering, which finds a class of degree one and weight two. -/
theorem exists_weightFiltration_puncturedLine :
    ∃ S : SmoothHypercovering ComplexVariety.puncturedLine,
      S.weightFiltration 1 1 = ⊥ ∧ S.weightFiltration 1 2 ≠ ⊥ := by
  obtain ⟨S⟩ := nonempty_smoothHypercovering ComplexVariety.puncturedLine
  obtain ⟨c, hc⟩ := DeligneWeightSanity.exists_ne_zero
  have := nontrivial_of_ne c 0 hc
  refine ⟨S, (weightFiltration_puncturedLine S).1, ?_⟩
  rw [(weightFiltration_puncturedLine S).2]
  exact top_ne_bot

/-- The triangle of lines in the plane has a class of degree one and weight zero. -/
theorem weightFiltration_triangle
    (S : SmoothHypercovering (ComplexVariety.ofPair isZariskiClosedPair_triangle)) :
    S.weightFiltration 1 0 ≠ ⊥ := fun h => WeightFiltrationSanity.loopClass_ne_zero <| by
  rw [← Submodule.mem_bot ℚ, ← h, weightFiltration_eq]
  exact DeligneWeightSanity.loopClass_mem

end ComparisonTheorems.DeligneWeight.FiltrationSanity
