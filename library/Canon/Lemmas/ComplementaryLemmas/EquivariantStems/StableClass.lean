import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.FixedPoints
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.C2Comparison
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.DegreeZero
import Canon.Lemmas.ComplementaryLemmas.EtaEssential.StableClass

/-!
# Stable classes of maps of spheres

The stable class of a based map of one-point compactifications, in terms of stable maps.
-/

open CategoryTheory Limits Topology OnePoint Set SymmetricSpectrum FurtherTheory.StableConjugation
open scoped unitInterval

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d e : ℕ} {l : ℤ}

/-- A map of one-point compactifications in coordinates. -/
def inCoordinates (φ : (Fin d → ℝ) ≃ₜ X) (ψ : (Fin e → ℝ) ≃ₜ Y) (f : OnePoint X → OnePoint Y) :
    BasedMap (Fin d → ℝ) (Fin e → ℝ) :=
  ⟨fun a => ψ.symm.onePointCongr (f (φ a))⟩

lemma piCongrLeft_refl (n : ℕ) (h : n = n) :
    Homeomorph.piCongrLeft (Y := fun _ : Fin n => ℝ) (finCongr h) = .refl (Fin n → ℝ) :=
  Homeomorph.ext fun a => funext fun i => by
    exact Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => ℝ) (finCongr rfl) a i

/-- The stable class of a based map of one-point compactifications is the class of the stable map
that acts on the first coordinates. -/
theorem isStableClass_iff {φ : (Fin d → ℝ) ≃ₜ X} {ψ : (Fin e → ℝ) ≃ₜ Y}
    {f : C(OnePoint X, OnePoint Y)} {x : stableStem l} : IsStableClass φ ψ f x ↔
      (∃ j : ℕ, l.toNat + j + 2 = d ∧ (-l).toNat + j + 2 = e) ∧ f ∞ = ∞ ∧
        ∃ h : IsStableMap false (l, 0) (act (lead d) (lead e) (inCoordinates φ ψ f)),
          toStem l x = Stem.mk _ h := by
  have key (j : ℕ) (hd : l.toNat + j + 2 = d) (he : (-l).toNat + j + 2 = e) (hf : f ∞ = ∞) :
      ∃ h : IsStableMap false (l, 0) (act (lead d) (lead e) (inCoordinates φ ψ f)),
        toStem l (colimit.ι (stableStemLevels l) j (Additive.ofMul (sphereClass
          ((Homeomorph.piCongrLeft (finCongr hd)).trans φ)
          ((Homeomorph.piCongrLeft (finCongr he)).trans ψ) f hf))) = Stem.mk _ h := by
    subst hd he
    let p : GenLoop (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞ :=
      ⟨(ψ.symm.onePointCongr : C(OnePoint Y, sphere ((-l).toNat + j + 2))).comp
        (f.comp ((φ.onePointCongr : C(sphere (l.toNat + j + 2), OnePoint X)).comp
          (fundamentalLoop _).1)), fun t ht => by
        change ψ.symm.onePointCongr (f (φ.onePointCongr ((fundamentalLoop _).1 t))) = ∞
        rw [(fundamentalLoop _).2 t ht]
        exact congrArg ψ.symm.onePointCongr hf⟩
    have h1 : ofLoop (d := l.toNat + j + 1) p = inCoordinates φ ψ f := BasedMap.ext fun a => by
      obtain ⟨u, hu⟩ := (isQuotientMap_cubeToSphere (l.toNat + j + 1)).surjective
        (a : sphere (l.toNat + j + 1 + 1))
      have h2 := extend_ofLoop (d := l.toNat + j + 1) p u
      rw [hu, extend_coe] at h2
      refine h2.trans ?_
      change ψ.symm.onePointCongr (f (φ.onePointCongr (fundamentalLoop _ u))) = _
      rw [EtaEssential.fundamentalLoop_succ_apply, hu]
      rfl
    have h2 : stableLoop (d := l.toNat + j + 1) p = act (lead _) (lead _) (inCoordinates φ ψ f) :=
      congrArg (BasedMap.act _ _) h1
    refine ⟨h2 ▸ isStable_stableLoop (d := l.toNat + j + 1) (p := fun _ => p) (by omega)
      (p.1.continuous.comp continuous_snd), ?_⟩
    rw [piCongrLeft_refl, piCongrLeft_refl]
    exact (toStem_loopClass p).trans (Stem.mk_congr h2)
  constructor
  · rintro ⟨j, hd, he, hf, rfl⟩
    exact ⟨⟨j, hd, he⟩, hf, key j hd he hf⟩
  · rintro ⟨⟨j, hd, he⟩, hf, h, h'⟩
    obtain ⟨h1, h2⟩ := key j hd he hf
    exact ⟨j, hd, he, hf, toStem_injective l (h'.trans h2.symm)⟩

/-! ### Geometric fixed points -/

lemma lead_apply (p : ℕ) (a : Fin p → ℝ) (x y : ℕ → ℝ) :
    lead p (a, (x, y)) = (prepend p (a, x), y) :=
  Prod.ext rfl (funext fun i => by
    change (if h : i < 0 then (default : Fin 0 → ℝ) ⟨i, h⟩ else y (i - 0)) = y i
    exact dif_neg (Nat.not_lt_zero i))

lemma front_zero (p q : ℕ) (a : Fin p → ℝ) (x : ℕ → ℝ) :
    front p q ((a, 0), (x, 0)) = (prepend p (a, x), 0) :=
  Prod.ext rfl (funext fun i => by
    change (if h : i < q then (0 : ℝ) else 0) = 0
    split_ifs <;> rfl)

lemma inCoordinates_refl (f : sphere d → sphere e) (a : Fin d → ℝ) :
    inCoordinates (.refl _) (.refl _) f a = f a := by
  change (Homeomorph.refl (Fin e → ℝ)).symm.onePointCongr (f a) = f a
  generalize f a = z
  induction z using OnePoint.rec <;> rfl

/-- The geometric fixed points of a stable `C₂`-map are given by the map of fixed points. -/
lemma fixed_sphereMap (f : C2SphereMap) : fixed (sphereMap f.map) = BasedMap.act (lead f.p)
    (lead f.m) (inCoordinates (.refl _) (.refl _) f.fixedPoints) := by
  refine ext_along (lead f.p) fun a ⟨x, y⟩ => ?_
  have h (z : sphere f.m)
      (hz : inCoordinates (.refl _) (.refl _) f.fixedPoints a = z) :
      ofSphere f.map (a, 0) = SignSphere.incl f.m f.n z := by
    rw [← hz, inCoordinates_refl]
    exact (f.exists_incl_eq a).choose_spec.symm
  obtain h1 | ⟨b, h1⟩ :=
    (inCoordinates (.refl _) (.refl _) f.fixedPoints : BasedMap _ _).eq_infty_or a
  · rw [act_infty h1, lead_apply]
    refine fixed_infty y ?_
    rw [← front_zero f.p f.q]
    exact act_infty (h ∞ h1) _
  · rw [act_coe h1, lead_apply, lead_apply]
    refine fixed_coe (z' := 0) ?_
    rw [← front_zero f.p f.q, ← front_zero f.m f.n]
    exact act_coe (h b h1) _

/-! ### The underlying class -/

lemma act_self {A E : Type*} [TopologicalSpace A] [TopologicalSpace E] (c : A × E ≃ₜ E) :
    BasedMap.act c c (ofFun id) = 1 :=
  ext_along c fun a x => act_coe (c := c) (c' := c) (k := ofFun id) (a := a) rfl x

/-- A homeomorphism of the first coordinates, as an invertible map of all coordinates. -/
def actUnit {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    (c : A × E ≃ₜ E) (c' : B × E ≃ₜ E) (s : A ≃ₜ B) : (BasedMap E E)ˣ where
  val := BasedMap.act c c' (ofFun s)
  inv := BasedMap.act c' c (ofFun s.symm)
  val_inv := by
    rw [act_mul_act, ofFun_comp, ← act_self c']
    exact congrArg (fun h => BasedMap.act c' c' (ofFun h)) (funext s.apply_symm_apply)
  inv_val := by
    rw [act_mul_act, ofFun_comp, ← act_self c]
    exact congrArg (fun h => BasedMap.act c c (ofFun h)) (funext s.symm_apply_apply)

/-- The identification of the first `p` coordinates with trivial action and the first `q`
coordinates with sign with the first `p + q` coordinates with trivial action. -/
def straighten (p q : ℕ) : (BasedMap Coordinates Coordinates)ˣ :=
  actUnit (front p q) (lead (p + q)) (Fin.appendHomeomorph p q)

lemma isLevel_straighten (p q : ℕ) : IsLevel (p, q) (p + q, 0) (straighten p q).1 := fun K => by
  rw [← shift_front, ← shift_lead]
  exact act_mul_shift _ K

lemma isStable_straighten (p q : ℕ) : IsStableMap false (-q, q) (straighten p q).1 where
  family := IsFamily.act _ _ (isFamily_const (continuous_extend_homeomorph _))
  level := ⟨_, _, ⟨by simp, by simp⟩, fun _ => isLevel_straighten p q⟩
  equivariant h := by cases h

lemma isStable_straighten_inv (p q : ℕ) : IsStableMap false (q, -q) (straighten p q)⁻¹.1 where
  family := IsFamily.act _ _ (isFamily_const (continuous_extend_homeomorph _))
  level := ⟨_, _, ⟨by simp, by simp⟩, fun _ => (isLevel_straighten p q).inv⟩
  equivariant h := by cases h

lemma inCoordinates_mul_straighten {p q m n : ℕ} (f : SignSphere p q → SignSphere m n) :
    BasedMap.act (lead (p + q)) (lead (m + n)) (inCoordinates (Fin.appendHomeomorph p q).symm
      (Fin.appendHomeomorph m n).symm f) * (straighten p q).1 =
        (straighten m n).1 * sphereMap f := by
  refine (act_mul_act _ _).trans (Eq.trans ?_ (act_mul_act _ _).symm)
  congr 1
  refine BasedMap.ext fun v => ?_
  change (Fin.appendHomeomorph m n).onePointCongr (f ((Fin.appendHomeomorph p q).symm
    (Fin.appendHomeomorph p q v))) = (ofFun (Fin.appendHomeomorph m n)).extend (f v)
  rw [Homeomorph.symm_apply_apply]
  generalize f v = z
  induction z using OnePoint.rec <;> rfl

lemma isStable_move_neg (b : ℤ) : IsStableMap false (b, -b) (move ^ (-b)).1 := by
  simpa using isStable_move_zpow (-b)

/-- A class of degree `a + b σ` regarded as a class of degree `a + b`, without the action. -/
def trivialize {a b k : ℤ} (h : a + b = k) (x : Stem false (a, b)) : Stem false (k, 0) :=
  Stem.comp (by ext <;> simp [h]) x (Stem.mk _ (isStable_move_neg b))

lemma Stem.twist_eq_or_eq_neg {d : ℤ × ℤ} (k : ℤ × ℤ) (x : Stem false d) :
    twist k x = x ∨ twist k x = -x :=
  (Int.even_or_odd (k.1 + k.2)).imp (twist_of_even · x) (twist_of_odd · x)

/-- The underlying class of a based `C₂`-map is, up to sign, the class of the stable `C₂`-map, if
coordinates with sign are exchanged for trivial ones. -/
theorem toStem_eq_or_eq_neg {p q m n : ℕ} {f : C(SignSphere p q, SignSphere m n)} {a b k : ℤ}
    {x : stableStem k}
    (h : IsStableClass (Fin.appendHomeomorph p q).symm (Fin.appendHomeomorph m n).symm f x)
    (hq : (q : ℤ) = n + b) (hk : a + b = k)
    (hf : IsStableMap false (a, b) (sphereMap f)) :
    toStem k x = trivialize hk (Stem.mk _ hf) ∨ toStem k x = -trivialize hk (Stem.mk _ hf) := by
  obtain ⟨-, -, hU, hx⟩ := isStableClass_iff.1 h
  have h1 := inCoordinates_mul_straighten f
  have h2 := isStable_straighten m n
  have h3 := isStable_straighten_inv p q
  have h4 : IsStableMap false (b, -b) (straighten m n * (straighten p q)⁻¹).1 :=
    h2.mul (by ext <;> simp [hq]) h3
  have h5 : IsStableMap false (-(b, -b)) (straighten m n * (straighten p q)⁻¹)⁻¹.1 := by
    rw [mul_inv_rev, inv_inv]
    exact (isStable_straighten p q).mul (by ext <;> simp [hq]) (isStable_straighten_inv m n)
  have h6 : IsStableMap false (-(b, -b)) (move ^ (-b))⁻¹.1 := by
    simpa using isStable_move_zpow b
  have h7 : Stem.mk _ hU = Stem.comp (d := (a - n, b + n)) (by ext <;> simp [hq, ← hk] <;> ring)
      (Stem.comp (by ext <;> simp <;> ring) (Stem.mk _ h2) (Stem.mk _ hf)) (Stem.mk _ h3) :=
    Stem.mk_congr (((Units.eq_mul_inv_iff_mul_eq _).2 h1).trans rfl)
  have h8 : ((-(n : ℤ), (n : ℤ)) + ((q : ℤ), -(q : ℤ)) : ℤ × ℤ) = (b, -b) := by
    ext <;> simp [hq]
  have h9 : Stem.comp h8 (Stem.mk _ h2) (Stem.mk _ h3) = Stem.mk _ h4 := rfl
  rw [hx, h7, Stem.comp_comm _ (Stem.mk _ h2), Stem.comp_twist_left,
    Stem.comp_assoc _ _ h8 (by ext <;> simp [hk]) (Stem.mk _ hf), h9]
  rcases Stem.mk_eq_or_eq_neg h4 (isStable_move_neg b) h5 h6 with h | h
  · rw [h]
    exact Stem.twist_eq_or_eq_neg _ _
  · rw [h, Stem.comp_neg]
    refine (Stem.twist_eq_or_eq_neg _ _).symm.imp (fun h => ?_) fun h => h
    exact h.trans (neg_neg _)

/-! ### Independence of the coordinates -/

lemma isStable_actUnit (s : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) :
    IsStableMap false 0 (actUnit (lead d) (lead d) s).1 where
  family := IsFamily.act _ _ (isFamily_const (continuous_extend_homeomorph s))
  level := ⟨(d, 0), (d, 0), ⟨by simp, by simp⟩, fun _ K => by
    rw [← shift_lead]
    exact act_mul_shift _ K⟩
  equivariant h := by cases h

lemma mk_actUnit (s : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) :
    Stem.mk _ (isStable_actUnit s) = Stem.one false rfl ∨
      Stem.mk _ (isStable_actUnit s) = -Stem.one false rfl :=
  Stem.mk_eq_or_eq_neg (V := 1) (isStable_actUnit s) isStable_one
    (by rw [neg_zero]; exact isStable_actUnit s.symm) (by simpa using isStable_one)

/-- In other coordinates the stable class of a map is the same up to sign. -/
theorem eq_or_eq_neg_of_isStableClass {φ φ' : (Fin d → ℝ) ≃ₜ X} {ψ ψ' : (Fin e → ℝ) ≃ₜ Y}
    {f : C(OnePoint X, OnePoint Y)} {x x' : stableStem l} (h : IsStableClass φ ψ f x)
    (h' : IsStableClass φ' ψ' f x') : x = x' ∨ x = -x' := by
  obtain ⟨-, -, h1, h2⟩ := isStableClass_iff.1 h
  obtain ⟨-, -, h3, h4⟩ := isStableClass_iff.1 h'
  have h5 : BasedMap.act (lead d) (lead e) (inCoordinates φ ψ f) =
      (actUnit (lead e) (lead e) (ψ'.trans ψ.symm)).1 *
        BasedMap.act (lead d) (lead e) (inCoordinates φ' ψ' f) *
          (actUnit (lead d) (lead d) (φ.trans φ'.symm)).1 := by
    change _ = BasedMap.act (lead e) (lead e) (ofFun (ψ'.trans ψ.symm)) *
      BasedMap.act (lead d) (lead e) (inCoordinates φ' ψ' f) *
        BasedMap.act (lead d) (lead d) (ofFun (φ.trans φ'.symm))
    rw [act_mul_act, act_mul_act]
    refine congrArg _ (BasedMap.ext fun a => ?_)
    change ψ.symm.onePointCongr (f (φ a)) =
      (ofFun (ψ'.trans ψ.symm)).extend (ψ'.symm.onePointCongr (f (φ' (φ'.symm (φ a)))))
    rw [φ'.apply_symm_apply]
    generalize f (φ a) = z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (congrArg ψ.symm (ψ'.apply_symm_apply z).symm)
  have h6 : toStem l x = Stem.comp (add_zero _) (Stem.comp (zero_add _)
      (Stem.mk _ (isStable_actUnit (ψ'.trans ψ.symm))) (toStem l x'))
        (Stem.mk _ (isStable_actUnit (φ.trans φ'.symm))) := by
    rw [h2, h4]
    exact Stem.mk_congr h5
  rw [← (toStem_injective l).eq_iff, ← (toStem_injective l).eq_iff (a := x), map_neg, h6]
  rcases mk_actUnit (ψ'.trans ψ.symm) with h | h <;>
    rcases mk_actUnit (φ.trans φ'.symm) with h' | h' <;> simp [h, h', Stem.comp_neg, Stem.neg_comp]

end ComplementaryLemmas.EquivariantStems
