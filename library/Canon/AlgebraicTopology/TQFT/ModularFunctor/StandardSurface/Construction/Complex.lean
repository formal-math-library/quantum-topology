import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Complex

open Geometry Geometry.SimplicialComplex

/-- The standard basis vector `b i` of `ℝ^ι`. -/
abbrev b {ι : Type*} [DecidableEq ι] (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1

section basis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma linearIndependent_b : LinearIndependent ℝ (b (ι := ι)) := by
  have h := (EuclideanSpace.basisFun ι ℝ).orthonormal.linearIndependent
  have hb : ⇑(EuclideanSpace.basisFun ι ℝ) = b := funext fun i => by simp [b]
  rwa [hb] at h

lemma b_injective : Function.Injective (b (ι := ι)) := linearIndependent_b.injective

lemma affineIndependent_b (P : PreAbstractSimplicialComplex ι) :
    AffineIndependent ℝ (Subtype.val :
      (⋃ s ∈ (P.map b).faces, (s : Set (EuclideanSpace ℝ ι))) → EuclideanSpace ℝ ι) := by
  refine linearIndependent_b.affineIndependent.range.mono fun x hx => ?_
  simp only [Set.mem_iUnion, Finset.mem_coe] at hx
  obtain ⟨_, ⟨u, -, rfl⟩, hx⟩ := hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨i, rfl⟩

/-- The realisation of an abstract complex on `ι` in `ℝ^ι` on the standard basis vectors. -/
def onEuclidean (P : PreAbstractSimplicialComplex ι) : SimplicialComplex ℝ (EuclideanSpace ℝ ι) :=
  ofAffineIndependent (P.map b) (affineIndependent_b P)

lemma image_mem_onEuclidean (P : PreAbstractSimplicialComplex ι) (u : Finset ι) :
    u.image b ∈ (onEuclidean P).faces ↔ u ∈ P.faces :=
  ⟨fun ⟨_, hw, h⟩ => Finset.image_injective b_injective h ▸ hw, fun h => ⟨u, h, rfl⟩⟩

lemma exists_image_of_mem_onEuclidean {P : PreAbstractSimplicialComplex ι}
    {t : Finset (EuclideanSpace ℝ ι)} (ht : t ∈ (onEuclidean P).faces) :
    ∃ u : Finset ι, u.image b = t ∧ u ∈ P.faces :=
  let ⟨u, hu, h⟩ := ht; ⟨u, h, hu⟩

end basis

section tri

variable {V ι : Type} [Fintype V] (K : Tri V ι)

lemma bv_eq (v : V) : bv v = b (Fintype.equivFin V v) := rfl

lemma bv_injective : Function.Injective (bv (V := V)) :=
  b_injective.comp (Fintype.equivFin V).injective

lemma affineIndependent_bv : AffineIndependent ℝ (bv (V := V)) :=
  (linearIndependent_b.comp _ (Fintype.equivFin V).injective).affineIndependent

/-- the faces of `K`, transported to `Fin (card V)` -/
def absCx : PreAbstractSimplicialComplex (Fin (Fintype.card V)) where
  faces := {u | u.Nonempty ∧ ∃ f, K.pos f ∧
    u ⊆ Finset.univ.image (Fintype.equivFin V ∘ f)}
  isRelLowerSet_faces := by
    intro u hu
    refine ⟨hu.1, fun t ht htne => ⟨htne, ?_⟩⟩
    obtain ⟨f, hf, hu⟩ := hu.2
    exact ⟨f, hf, ht.trans hu⟩

/-- `K` realised on the basis vectors -/
def cx : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card V))) := onEuclidean (absCx K)

lemma isCx : IsCx K (cx K) := by
  intro s
  constructor
  · intro hs
    obtain ⟨u, rfl, hu, f, hf, hsub⟩ := exists_image_of_mem_onEuclidean hs
    refine ⟨hu.image _, f, hf, ?_⟩
    have h : Finset.univ.image (bv ∘ f) =
        (Finset.univ.image (Fintype.equivFin V ∘ f)).image b := by
      rw [Finset.image_image]; rfl
    rw [h]
    exact Finset.image_subset_image hsub
  · rintro ⟨hne, f, hf, hsub⟩
    have hs : (Finset.univ.filter fun i => b i ∈ s).image b = s := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hsub hx)
        exact ⟨_, hx, rfl⟩
    show _ ∈ (onEuclidean (absCx K)).faces
    rw [← hs, image_mem_onEuclidean]
    refine ⟨?_, f, hf, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hsub hx)
      exact ⟨Fintype.equivFin V (f j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    · intro i hi
      have hi' : b i ∈ s := (Finset.mem_filter.1 hi).2
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hsub hi')
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, b_injective hj⟩

open Equiv

/-- `F` is the image of a positive ordering of a triangle of `K` -/
def PosF (F : Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card V))) : Prop :=
  ∃ f, K.pos f ∧ F = bv ∘ f

lemma posF_bv (g : Fin 3 → V) : PosF K (bv ∘ g) ↔ K.pos g := by
  constructor
  · rintro ⟨f, hf, h⟩
    have : g = f := funext fun x => bv_injective (congrFun h x)
    exact this ▸ hf
  · intro h; exact ⟨g, h, rfl⟩

/-- the six permutations of `Fin 3`: three rotations, three rotations after a transposition -/
lemma perm_cases : ∀ q : Perm (Fin 3),
    (Perm.sign q = 1 ∧ (q = 1 ∨ q = finRotate 3 ∨ q = finRotate 3 * finRotate 3)) ∨
    (Perm.sign q ≠ 1 ∧ (q = swap 0 1 ∨ q = finRotate 3 * swap 0 1 ∨
      q = finRotate 3 * finRotate 3 * swap 0 1)) := by decide

omit [Fintype V] in
lemma pos_comp_iff {K : Tri V ι} (hK : K.Good) {f : Fin 3 → V} (hf : K.pos f)
    (q : Perm (Fin 3)) : K.pos (f ∘ q) ↔ Perm.sign q = 1 := by
  rcases perm_cases q with ⟨hs, h | h | h⟩ | ⟨hs, h | h | h⟩ <;> subst h
  · exact iff_of_true hf hs
  · exact iff_of_true (hK.cyc f hf) hs
  · exact iff_of_true (hK.cyc _ (hK.cyc f hf)) hs
  · exact iff_of_false (hK.asym f hf) hs
  · exact iff_of_false (hK.asym _ (hK.cyc f hf)) hs
  · exact iff_of_false (hK.asym _ (hK.cyc _ (hK.cyc f hf))) hs

/-- `+1` on positive orderings of triangles, `-1` on negative ones, `0` elsewhere -/
def oFun (F : Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card V))) : ℤ :=
  if PosF K F then 1 else if PosF K (F ∘ swap 0 1) then -1 else 0

lemma oFun_bv {K : Tri V ι} (hK : K.Good) {f : Fin 3 → V} (hf : K.pos f)
    (q : Perm (Fin 3)) : oFun K (bv ∘ f ∘ q) = Perm.sign q := by
  unfold oFun
  have h1 : PosF K (bv ∘ f ∘ q) ↔ Perm.sign q = 1 :=
    (posF_bv K _).trans (pos_comp_iff hK hf q)
  have h2 : PosF K ((bv ∘ f ∘ q) ∘ swap 0 1) ↔ Perm.sign q = -1 := by
    rw [show (bv ∘ f ∘ q) ∘ swap 0 1 = bv ∘ f ∘ ⇑(q * swap 0 1 : Perm (Fin 3)) from rfl,
      posF_bv, pos_comp_iff hK hf, Perm.sign_mul, Perm.sign_swap (by decide)]
    rcases Int.units_eq_one_or (Perm.sign q) with h | h <;> simp [h]
  rcases Int.units_eq_one_or (Perm.sign q) with h | h
  · rw [if_pos (h1.2 h), h]; rfl
  · rw [if_neg (by rw [h1, h]; decide), if_pos (h2.2 h), h]; rfl

lemma isOrderedFace_of_posF {K : Tri V ι} (hK : K.Good)
    {F : Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card V))} (hF : PosF K F) :
    (cx K).IsOrderedFace F := by
  obtain ⟨f, hf, rfl⟩ := hF
  exact ⟨bv_injective.comp (hK.inj f hf),
    (isCx K _).2 ⟨Finset.univ_nonempty.image _, f, hf, subset_rfl⟩⟩

lemma isOrderedFace_comp {F : Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card V))}
    (w : Perm (Fin 3)) : (cx K).IsOrderedFace (F ∘ w) ↔ (cx K).IsOrderedFace F := by
  unfold IsOrderedFace
  rw [← Finset.image_image, Finset.image_univ_of_surjective w.surjective]
  exact and_congr (w.injective_comp F) Iff.rfl

lemma oFun_eq_zero {K : Tri V ι} (hK : K.Good)
    {F : Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card V))} (hF : ¬ (cx K).IsOrderedFace F) :
    oFun K F = 0 := by
  unfold oFun
  rw [if_neg fun h => hF (isOrderedFace_of_posF hK h),
    if_neg fun h => hF ((isOrderedFace_comp K _).1 (isOrderedFace_of_posF hK h))]

/-- an ordered face is a permuted positive ordering of a triangle -/
lemma exists_of_isOrderedFace {F : Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card V))}
    (hF : (cx K).IsOrderedFace F) : ∃ f, ∃ q : Perm (Fin 3), K.pos f ∧ F = bv ∘ f ∘ q := by
  obtain ⟨-, f, hf, hsub⟩ := (isCx K _).1 hF.2
  have hmem : ∀ r, ∃ j, bv (f j) = F r := fun r => by
    obtain ⟨j, -, hj⟩ :=
      Finset.mem_image.1 (hsub (Finset.mem_image_of_mem F (Finset.mem_univ r)))
    exact ⟨j, hj⟩
  choose g hg using hmem
  have hFg : F = bv ∘ f ∘ g := funext fun r => (hg r).symm
  have hinj : Function.Injective g := fun x y h => hF.1 (by rw [← hg x, ← hg y, h])
  exact ⟨f, Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), hf, hFg⟩

omit [Fintype V] in
lemma opp' {K : Tri V ι} (hK : K.Good) {h h' : Fin 3 → V} (hh : K.pos h) (hh' : K.pos h')
    (h1 : h 1 = h' 1) (h2 : h 2 = h' 2) : h 0 = h' 0 := by
  have e : ∀ k : Fin 3 → V, k = ![k 0, k 1, k 2] := fun k => funext fun r => by
    fin_cases r <;> rfl
  exact hK.opp (h 0) (h' 0) (h' 1) (h' 2) (by rw [← h1, ← h2, ← e h]; exact hh)
    (by rw [← e h']; exact hh')

omit [Fintype V] in
lemma same_sign {K : Tri V ι} (hK : K.Good) {f f' : Fin 3 → V} {q q' : Perm (Fin 3)}
    (hf : K.pos f) (hf' : K.pos f') (hs : Perm.sign q = Perm.sign q')
    (h1 : f (q 1) = f' (q' 1)) (h2 : f (q 2) = f' (q' 2)) : f (q 0) = f' (q' 0) := by
  rcases Int.units_eq_one_or (Perm.sign q) with h | h
  · exact opp' hK ((pos_comp_iff hK hf q).2 h) ((pos_comp_iff hK hf' q').2 (hs ▸ h)) h1 h2
  · have hc : ∀ w : Perm (Fin 3), Perm.sign w = -1 → Perm.sign (w * swap 1 2) = 1 :=
      fun w hw => by rw [Perm.sign_mul, hw, Perm.sign_swap (by decide)]; rfl
    have k : ∀ w : Perm (Fin 3), (w * swap 1 2 : Perm (Fin 3)) 0 = w 0 ∧
        (w * swap 1 2 : Perm (Fin 3)) 1 = w 2 ∧ (w * swap 1 2 : Perm (Fin 3)) 2 = w 1 :=
      fun w => by
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne]
    have := opp' hK ((pos_comp_iff hK hf _).2 (hc q h))
      ((pos_comp_iff hK hf' _).2 (hc q' (hs ▸ h)))
      (by simp only [Function.comp_apply, (k q).2.1, (k q').2.1]; exact h2)
      (by simp only [Function.comp_apply, (k q).2.2, (k q').2.2]; exact h1)
    simpa only [Function.comp_apply, (k q).1, (k q').1] using this

/-- the orientation of `cx K` in which the positive orderings of `K` are positive -/
def orient {K : Tri V ι} (hK : K.Good) : (cx K).Orientation 2 where
  toFun := oFun K
  toFun_eq_zero _ hF := oFun_eq_zero hK hF
  toFun_eq_one_or F hF := by
    obtain ⟨f, q, hf, rfl⟩ := exists_of_isOrderedFace K hF
    rw [oFun_bv hK hf]
    rcases Int.units_eq_one_or (Perm.sign q) with h | h <;> simp [h]
  toFun_comp_perm F w := by
    by_cases hF : (cx K).IsOrderedFace F
    · obtain ⟨f, q, hf, rfl⟩ := exists_of_isOrderedFace K hF
      rw [show (bv ∘ f ∘ q) ∘ w = bv ∘ f ∘ ⇑(q * w) from rfl, oFun_bv hK hf, oFun_bv hK hf,
        Perm.sign_mul, Units.val_mul, mul_comm]
    · rw [oFun_eq_zero hK hF, oFun_eq_zero hK (fun h => hF ((isOrderedFace_comp K w).1 h)),
        mul_zero]
  opposite a a' g haa' _ ha ha' := by
    obtain ⟨f, q, hf, hF⟩ := exists_of_isOrderedFace K ha
    obtain ⟨f', q', hf', hF'⟩ := exists_of_isOrderedFace K ha'
    have e : ∀ r : Fin 2, f (q r.succ) = f' (q' r.succ) := fun r => by
      have h := congrFun hF r.succ
      have h' := congrFun hF' r.succ
      simp only [Fin.cons_succ, Function.comp_apply] at h h'
      exact bv_injective (h.symm.trans h')
    have hne : Perm.sign q ≠ Perm.sign q' := fun hs => haa' (by
      have h := congrFun hF 0
      have h' := congrFun hF' 0
      simp only [Fin.cons_zero, Function.comp_apply] at h h'
      rw [h, h', same_sign hK hf hf' hs (e 0) (e 1)])
    rw [hF, hF', oFun_bv hK hf, oFun_bv hK hf']
    rcases Int.units_eq_one_or (Perm.sign q) with h | h <;>
      rcases Int.units_eq_one_or (Perm.sign q') with h' | h'
    · exact (hne (h.trans h'.symm)).elim
    · simp [h, h']
    · simp [h, h']
    · exact (hne (h.trans h'.symm)).elim

end tri

end Complex

theorem cxEx : CxEx := by
  intro V ι _ K hK
  refine ⟨Complex.affineIndependent_bv, Complex.cx K, Complex.isCx K, Complex.orient hK,
    fun f hf => ?_⟩
  have h := Complex.oFun_bv hK hf 1
  rw [Equiv.Perm.sign_one, Units.val_one] at h
  exact h

namespace GoodComplex

variable {n : ℕ}

/-- the three cyclic readings of a positive triangle -/
def P3 (a b c : Vx n) : Prop := Gen n a b c ∨ Gen n b c a ∨ Gen n c a b

lemma pos_iff (a b c : Vx n) : (Kn n).pos ![a, b, c] ↔ P3 a b c := Iff.rfl

lemma P3.cyc {a b c : Vx n} (h : P3 a b c) : P3 b c a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma gen_iff (a b c : Vx n) : Gen n a b c ↔ ∃ j,
    (a, b, c) = (vB j 0, vB j 1, vI j 1) ∨ (a, b, c) = (vB j 1, vB j 2, vI j 2) ∨
    (a, b, c) = (vB j 0, vI j 1, vI j 0) ∨ (a, b, c) = (vB j 1, vI j 2, vI j 1) ∨
    (a, b, c) = (vB j 2, vB j 3, vI j 2) ∨ (a, b, c) = (vB j 3, vB j 0, vI j 3) ∨
    (a, b, c) = (vB j 3, vI j 3, vI j 2) ∨ (a, b, c) = (vB j 0, vI j 0, vI j 3) ∨
    (a, b, c) = (vI j 3, vI j 0, vF) ∨ (a, b, c) = (vI j 0, vI j 1, vF) ∨
    (a, b, c) = (vI j 1, vI j 2, vK) ∨ (a, b, c) = (vI j 2, vI j 3, vK) ∨
    (a, b, c) = (vI j 1, vK, vS j) ∨ (a, b, c) = (vI j 1, vS j, vF) ∨
    (a, b, c) = (vI (finRotate n j) 3, vF, vS j) ∨
    (a, b, c) = (vI (finRotate n j) 3, vS j, vK) := by
  constructor
  · intro h
    cases h with
    | c1 j m hm =>
      refine ⟨j, ?_⟩
      obtain rfl | rfl : m = 0 ∨ m = 1 := by revert m; decide
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | c2 j m hm =>
      refine ⟨j, ?_⟩
      obtain rfl | rfl : m = 0 ∨ m = 1 := by revert m; decide
      · simp
      · simp
    | c3 j m hm =>
      refine ⟨j, ?_⟩
      obtain rfl | rfl : m = 2 ∨ m = 3 := by revert m; decide
      · simp
      · simp
    | c4 j m hm =>
      refine ⟨j, ?_⟩
      obtain rfl | rfl : m = 2 ∨ m = 3 := by revert m; decide
      · simp
      · simp
    | f1 j => exact ⟨j, by simp⟩
    | f2 j => exact ⟨j, by simp⟩
    | k1 j => exact ⟨j, by simp⟩
    | k2 j => exact ⟨j, by simp⟩
    | s1 j => exact ⟨j, by simp⟩
    | s2 j => exact ⟨j, by simp⟩
    | s3 j => exact ⟨j, by simp⟩
    | s4 j => exact ⟨j, by simp⟩
  · rintro ⟨j, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · exact Gen.c1 j 0 (by decide)
    · exact Gen.c1 j 1 (by decide)
    · exact Gen.c2 j 0 (by decide)
    · exact Gen.c2 j 1 (by decide)
    · exact Gen.c3 j 2 (by decide)
    · exact Gen.c3 j 3 (by decide)
    · exact Gen.c4 j 2 (by decide)
    · exact Gen.c4 j 3 (by decide)
    · exact Gen.f1 j
    · exact Gen.f2 j
    · exact Gen.k1 j
    · exact Gen.k2 j
    · exact Gen.s1 j
    · exact Gen.s2 j
    · exact Gen.s3 j
    · exact Gen.s4 j

/-- split a positive triangle into the 48 explicit shapes -/
macro "expand " h:ident : tactic => `(tactic| (
  rcases $h:ident with $h:ident | $h:ident | $h:ident <;> rw [gen_iff] at $h:ident <;>
  obtain ⟨j, $h:ident | $h:ident | $h:ident | $h:ident | $h:ident | $h:ident | $h:ident |
    $h:ident | $h:ident | $h:ident | $h:ident | $h:ident | $h:ident | $h:ident | $h:ident |
    $h:ident⟩ := $h:ident <;>
  simp [vB, vI, vS, vF, vK, -finRotate_apply, -finRotate_symm_apply] at $h:ident <;>
  (try casesm* _ ∧ _) <;> subst_vars))

lemma tF {p q : Vx n} (h : P3 vF p q) : ∃ j, (p = vI j 3 ∧ q = vI j 0) ∨
    (p = vI j 0 ∧ q = vI j 1) ∨ (p = vI j 1 ∧ q = vS j) ∨
    (p = vS j ∧ q = vI (finRotate n j) 3) := by
  expand h <;> simp [vI, vS, -finRotate_apply, -finRotate_symm_apply]

lemma tK {p q : Vx n} (h : P3 vK p q) : ∃ j, (p = vI j 1 ∧ q = vI j 2) ∨
    (p = vI j 2 ∧ q = vI j 3) ∨ (p = vS j ∧ q = vI j 1) ∨
    (p = vI (finRotate n j) 3 ∧ q = vS j) := by
  expand h <;> simp [vI, vS, -finRotate_apply, -finRotate_symm_apply]

lemma tS {i : Fin n} {p q : Vx n} (h : P3 (vS i) p q) : (p = vI i 1 ∧ q = vK) ∨
    (p = vF ∧ q = vI i 1) ∨ (p = vK ∧ q = vI (finRotate n i) 3) ∨
    (p = vI (finRotate n i) 3 ∧ q = vF) := by
  expand h <;> simp [vI, vF, vK, -finRotate_apply, -finRotate_symm_apply]

lemma tI0 {i : Fin n} {p q : Vx n} (h : P3 (vI i 0) p q) : (p = vF ∧ q = vI i 3) ∨
    (p = vI i 1 ∧ q = vF) ∨ (p = vB i 0 ∧ q = vI i 1) ∨ (p = vI i 3 ∧ q = vB i 0) := by
  expand h <;> simp [vB, vI, vF, -finRotate_apply, -finRotate_symm_apply]

lemma tI1 {i : Fin n} {p q : Vx n} (h : P3 (vI i 1) p q) : (p = vB i 1 ∧ q = vI i 2) ∨
    (p = vB i 0 ∧ q = vB i 1) ∨ (p = vI i 0 ∧ q = vB i 0) ∨ (p = vI i 2 ∧ q = vK) ∨
    (p = vS i ∧ q = vF) ∨ (p = vK ∧ q = vS i) ∨ (p = vF ∧ q = vI i 0) := by
  expand h <;> simp [vB, vI, vS, vF, vK, -finRotate_apply, -finRotate_symm_apply]

lemma tI2 {i : Fin n} {p q : Vx n} (h : P3 (vI i 2) p q) : (p = vB i 3 ∧ q = vI i 3) ∨
    (p = vI i 1 ∧ q = vB i 1) ∨ (p = vB i 2 ∧ q = vB i 3) ∨ (p = vB i 1 ∧ q = vB i 2) ∨
    (p = vK ∧ q = vI i 1) ∨ (p = vI i 3 ∧ q = vK) := by
  expand h <;> simp [vB, vI, vK, -finRotate_apply, -finRotate_symm_apply]

lemma tI3 {i : Fin n} {p q : Vx n} (h : P3 (vI i 3) p q) : (p = vB i 0 ∧ q = vI i 0) ∨
    (p = vB i 3 ∧ q = vB i 0) ∨ (p = vI i 2 ∧ q = vB i 3) ∨
    (p = vS ((finRotate n).symm i) ∧ q = vK) ∨ (p = vK ∧ q = vI i 2) ∨
    (p = vF ∧ q = vS ((finRotate n).symm i)) ∨ (p = vI i 0 ∧ q = vF) := by
  expand h <;> simp [vB, vI, vS, vF, vK, -finRotate_apply, -finRotate_symm_apply]

lemma tB0 {i : Fin n} {p q : Vx n} (h : P3 (vB i 0) p q) : (p = vB i 1 ∧ q = vI i 1) ∨
    (p = vI i 1 ∧ q = vI i 0) ∨ (p = vI i 3 ∧ q = vB i 3) ∨ (p = vI i 0 ∧ q = vI i 3) := by
  expand h <;> simp [vB, vI, -finRotate_apply, -finRotate_symm_apply]

lemma tB1 {i : Fin n} {p q : Vx n} (h : P3 (vB i 1) p q) : (p = vB i 2 ∧ q = vI i 2) ∨
    (p = vI i 1 ∧ q = vB i 0) ∨ (p = vI i 2 ∧ q = vI i 1) := by
  expand h <;> simp [vB, vI, -finRotate_apply, -finRotate_symm_apply]

lemma tB2 {i : Fin n} {p q : Vx n} (h : P3 (vB i 2) p q) : (p = vB i 3 ∧ q = vI i 2) ∨
    (p = vI i 2 ∧ q = vB i 1) := by
  expand h <;> simp [vB, vI, -finRotate_apply, -finRotate_symm_apply]

lemma tB3 {i : Fin n} {p q : Vx n} (h : P3 (vB i 3) p q) : (p = vI i 2 ∧ q = vB i 2) ∨
    (p = vI i 3 ∧ q = vI i 2) ∨ (p = vB i 0 ∧ q = vI i 3) := by
  expand h <;> simp [vB, vI, -finRotate_apply, -finRotate_symm_apply]

lemma vx_cases (a : Vx n) : (∃ j, a = vB j 0) ∨ (∃ j, a = vB j 1) ∨ (∃ j, a = vB j 2) ∨
    (∃ j, a = vB j 3) ∨ (∃ j, a = vI j 0) ∨ (∃ j, a = vI j 1) ∨ (∃ j, a = vI j 2) ∨
    (∃ j, a = vI j 3) ∨ (∃ j, a = vS j) ∨ a = vF ∨ a = vK := by
  rcases a with ⟨j, m⟩ | ⟨j, m⟩ | j | b
  · obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
  · obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨j, rfl⟩))))))))
  · cases b
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr rfl)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl)))))))))

/-- read off the link table of the first vertex of a positive triangle -/
macro "tab " h:ident : tactic => `(tactic| first
  | replace $h:ident := tF $h:ident | replace $h:ident := tK $h:ident
  | replace $h:ident := tS $h:ident | replace $h:ident := tI0 $h:ident
  | replace $h:ident := tI1 $h:ident | replace $h:ident := tI2 $h:ident
  | replace $h:ident := tI3 $h:ident | replace $h:ident := tB0 $h:ident
  | replace $h:ident := tB1 $h:ident | replace $h:ident := tB2 $h:ident
  | replace $h:ident := tB3 $h:ident)

lemma P3.ne {a b c : Vx n} (h : P3 a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  expand h <;> simp [-finRotate_apply, -finRotate_symm_apply]

lemma P3.asym {a b c : Vx n} (h : P3 a b c) (h' : P3 b a c) : False := by
  replace h := h.cyc.cyc
  replace h' := h'.cyc.cyc
  (rcases vx_cases c with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl) <;> tab h <;> tab h' <;> casesm* _ ∨ _, ∃ _, _, _ ∧ _ <;> subst_vars <;>
    simp_all [vB, vI, vS, vF, vK, -finRotate_apply, -finRotate_symm_apply]

lemma P3.opp {a b p q : Vx n} (h : P3 a p q) (h' : P3 b p q) : a = b := by
  replace h := h.cyc
  replace h' := h'.cyc
  (rcases vx_cases p with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl) <;> tab h <;> tab h' <;> casesm* _ ∨ _, ∃ _, _, _ ∧ _ <;> subst_vars <;>
    simp_all [vB, vI, vS, vF, vK, -finRotate_apply, -finRotate_symm_apply]

lemma gc10 (j : Fin n) : Gen n (vB j 0) (vB j 1) (vI j 1) := Gen.c1 j 0 (by decide)
lemma gc11 (j : Fin n) : Gen n (vB j 1) (vB j 2) (vI j 2) := Gen.c1 j 1 (by decide)
lemma gc20 (j : Fin n) : Gen n (vB j 0) (vI j 1) (vI j 0) := Gen.c2 j 0 (by decide)
lemma gc21 (j : Fin n) : Gen n (vB j 1) (vI j 2) (vI j 1) := Gen.c2 j 1 (by decide)
lemma gc32 (j : Fin n) : Gen n (vB j 2) (vB j 3) (vI j 2) := Gen.c3 j 2 (by decide)
lemma gc33 (j : Fin n) : Gen n (vB j 3) (vB j 0) (vI j 3) := Gen.c3 j 3 (by decide)
lemma gc42 (j : Fin n) : Gen n (vB j 3) (vI j 3) (vI j 2) := Gen.c4 j 2 (by decide)
lemma gc43 (j : Fin n) : Gen n (vB j 0) (vI j 0) (vI j 3) := Gen.c4 j 3 (by decide)

lemma gs3 (j : Fin n) : Gen n (vI j 3) vF (vS ((finRotate n).symm j)) := by
  simpa [-finRotate_apply, -finRotate_symm_apply] using Gen.s3 (n := n) ((finRotate n).symm j)
lemma gs4 (j : Fin n) : Gen n (vI j 3) (vS ((finRotate n).symm j)) vK := by
  simpa [-finRotate_apply, -finRotate_symm_apply] using Gen.s4 (n := n) ((finRotate n).symm j)

/-- close a goal `Gen n a b c` by one of the sixteen explicit generators -/
macro "gtac" : tactic => `(tactic| first
  | exact gc10 _ | exact gc11 _ | exact gc20 _ | exact gc21 _ | exact gc32 _ | exact gc33 _
  | exact gc42 _ | exact gc43 _ | exact Gen.f1 _ | exact Gen.f2 _ | exact Gen.k1 _
  | exact Gen.k2 _ | exact Gen.s1 _ | exact Gen.s2 _ | exact Gen.s3 _ | exact Gen.s4 _
  | exact gs3 _ | exact gs4 _)

/-- close a goal `P3 a b c` -/
macro "ptac" : tactic => `(tactic| first
  | (refine Or.inl ?_; gtac) | (refine Or.inr (Or.inl ?_); gtac)
  | (refine Or.inr (Or.inr ?_); gtac))

lemma cover (hn : 0 < n) (v : Vx n) : ∃ p q, P3 v p q := by
  (rcases vx_cases v with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl)
  all_goals first
    | exact ⟨_, _, Or.inr (Or.inl (Gen.f1 ⟨0, hn⟩))⟩
    | exact ⟨_, _, Or.inr (Or.inl (Gen.k1 ⟨0, hn⟩))⟩
    | (apply Exists.intro; apply Exists.intro; ptac)

lemma bd_edge (i : Fin n) (m : Fin 4) : (∃ a, P3 a (vB i m) (vB i (m + 1))) ∧
    ∀ b, ¬ P3 b (vB i (m + 1)) (vB i m) := by
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
  all_goals refine ⟨⟨_, by ptac⟩, fun b h => ?_⟩
  all_goals replace h := h.cyc
  · replace h := tB1 h
    casesm* _ ∨ _, _ ∧ _ <;> simp_all [vB, vI]
  · replace h := tB2 h
    casesm* _ ∨ _, _ ∧ _ <;> simp_all [vB, vI]
  · replace h := tB3 h
    casesm* _ ∨ _, _ ∧ _ <;> simp_all [vB, vI]
  · replace h := tB0 h
    casesm* _ ∨ _, _ ∧ _ <;> simp_all [vB, vI]

lemma bd_all {a p q : Vx n} (h : P3 a p q) (hb : ∀ b, ¬ P3 b q p) :
    ∃ i m, p = vB i m ∧ q = vB i (m + 1) := by
  expand h
  all_goals first
    | exact ⟨_, _, rfl, rfl⟩
    | (exfalso; apply hb; ptac)

/-- consecutive elements of `x :: l` are related by `R` -/
def Path {α : Type} (R : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | x, y :: l => R x y ∧ Path R y l

lemma path_rel {α : Type} {R : α → α → Prop} :
    ∀ {x : α} {l : List α}, Path R x l → ∀ y ∈ x :: l, Relation.EqvGen R x y
  | x, [], _, y, hy => by
    rw [List.mem_singleton] at hy
    subst hy
    exact .refl _
  | x, z :: l, h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact .refl _
    · exact .trans _ _ _ (.rel _ _ h.1) (path_rel h.2 y hy)

macro "pathtac" : tactic => `(tactic| (simp only [Path]; and_intros <;> first | ptac | trivial))

lemma rot_ind (hn : 0 < n) (P : Fin n → Prop) (h0 : P ⟨0, hn⟩)
    (hs : ∀ j, P j → P (finRotate n j)) : ∀ j, P j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro j
  induction j using Fin.induction with
  | zero => exact h0
  | succ i ih => simpa using hs _ ih

/-- the link relation of a vertex -/
abbrev L (v : Vx n) : Vx n → Vx n → Prop := fun p q => P3 v p q

/-- the link vertices of v -/
abbrev InL (v p : Vx n) : Prop := ∃ x, P3 v p x ∨ P3 v x p

macro "lktac " hP:term ", " hp:term : tactic => `(tactic| (
  obtain ⟨x, h | h⟩ := $hp <;> tab h <;> casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;>
    exact path_rel $hP _ (by simp [vB, vI, vS, vF, vK, -finRotate_apply,
      -finRotate_symm_apply])))

lemma lkF (hn : 0 < n) (p : Vx n) (hp : InL vF p) : Relation.EqvGen (L vF) (vI ⟨0, hn⟩ 3) p := by
  have hP : ∀ j, Path (L vF) (vI j 3) [vI j 0, vI j 1, vS j, vI (finRotate n j) 3] := by
    intro j; pathtac
  have hall : ∀ j, Relation.EqvGen (L vF) (vI ⟨0, hn⟩ 3) (vI j 3) := by
    refine rot_ind hn _ (.refl _) fun j ih => ih.trans _ _ _ (path_rel (hP j) _ (by simp))
  obtain ⟨x, h | h⟩ := hp <;> replace h := tF h <;> obtain ⟨j, h⟩ := h <;>
    casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;>
    exact (hall j).trans _ _ _ (path_rel (hP j) _ (by simp))

lemma lkK (hn : 0 < n) (p : Vx n) (hp : InL vK p) : Relation.EqvGen (L vK) (vI ⟨0, hn⟩ 3) p := by
  have hP : ∀ j, Path (L vK) (vI (finRotate n j) 3) [vS j, vI j 1, vI j 2, vI j 3] := by
    intro j; pathtac
  have hall : ∀ j, Relation.EqvGen (L vK) (vI ⟨0, hn⟩ 3) (vI j 3) := by
    refine rot_ind hn _ (.refl _) fun j ih => ih.trans _ _ _ ?_
    exact (path_rel (hP j) _ (by simp)).symm.trans _ _ _ (.refl _)
  obtain ⟨x, h | h⟩ := hp <;> replace h := tK h <;> obtain ⟨j, h⟩ := h <;>
    casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;>
    exact (hall _).trans _ _ _ (path_rel (hP j) _ (by simp))

lemma lkS (i : Fin n) (p : Vx n) (hp : InL (vS i) p) : Relation.EqvGen (L (vS i)) vF p := by
  have hP : Path (L (vS i)) vF [vI i 1, vK, vI (finRotate n i) 3] := by pathtac
  lktac hP, hp

lemma lkI0 (i : Fin n) (p : Vx n) (hp : InL (vI i 0) p) : Relation.EqvGen (L (vI i 0)) vF p := by
  have hP : Path (L (vI i 0)) vF [vI i 3, vB i 0, vI i 1] := by pathtac
  lktac hP, hp

lemma lkI1 (i : Fin n) (p : Vx n) (hp : InL (vI i 1) p) :
    Relation.EqvGen (L (vI i 1)) (vB i 0) p := by
  have hP : Path (L (vI i 1)) (vB i 0) [vB i 1, vI i 2, vK, vS i, vF, vI i 0] := by pathtac
  lktac hP, hp

lemma lkI2 (i : Fin n) (p : Vx n) (hp : InL (vI i 2) p) :
    Relation.EqvGen (L (vI i 2)) (vI i 1) p := by
  have hP : Path (L (vI i 2)) (vI i 1) [vB i 1, vB i 2, vB i 3, vI i 3, vK] := by pathtac
  lktac hP, hp

lemma lkI3 (i : Fin n) (p : Vx n) (hp : InL (vI i 3) p) :
    Relation.EqvGen (L (vI i 3)) (vI i 2) p := by
  have hP : Path (L (vI i 3)) (vI i 2)
      [vB i 3, vB i 0, vI i 0, vF, vS ((finRotate n).symm i), vK] := by pathtac
  lktac hP, hp

lemma lkB0 (i : Fin n) (p : Vx n) (hp : InL (vB i 0) p) :
    Relation.EqvGen (L (vB i 0)) (vB i 1) p := by
  have hP : Path (L (vB i 0)) (vB i 1) [vI i 1, vI i 0, vI i 3, vB i 3] := by pathtac
  lktac hP, hp

lemma lkB1 (i : Fin n) (p : Vx n) (hp : InL (vB i 1) p) :
    Relation.EqvGen (L (vB i 1)) (vB i 2) p := by
  have hP : Path (L (vB i 1)) (vB i 2) [vI i 2, vI i 1, vB i 0] := by pathtac
  lktac hP, hp

lemma lkB2 (i : Fin n) (p : Vx n) (hp : InL (vB i 2) p) :
    Relation.EqvGen (L (vB i 2)) (vB i 3) p := by
  have hP : Path (L (vB i 2)) (vB i 3) [vI i 2, vB i 1] := by pathtac
  lktac hP, hp

lemma lkB3 (i : Fin n) (p : Vx n) (hp : InL (vB i 3) p) :
    Relation.EqvGen (L (vB i 3)) (vB i 0) p := by
  have hP : Path (L (vB i 3)) (vB i 0) [vI i 3, vI i 2, vB i 2] := by pathtac
  lktac hP, hp

lemma link (hn : 0 < n) (v p q : Vx n) (hp : InL v p) (hq : InL v q) :
    Relation.EqvGen (L v) p q := by
  (rcases vx_cases v with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl)
  · exact (lkB0 _ p hp).symm.trans _ _ _ (lkB0 _ q hq)
  · exact (lkB1 _ p hp).symm.trans _ _ _ (lkB1 _ q hq)
  · exact (lkB2 _ p hp).symm.trans _ _ _ (lkB2 _ q hq)
  · exact (lkB3 _ p hp).symm.trans _ _ _ (lkB3 _ q hq)
  · exact (lkI0 _ p hp).symm.trans _ _ _ (lkI0 _ q hq)
  · exact (lkI1 _ p hp).symm.trans _ _ _ (lkI1 _ q hq)
  · exact (lkI2 _ p hp).symm.trans _ _ _ (lkI2 _ q hq)
  · exact (lkI3 _ p hp).symm.trans _ _ _ (lkI3 _ q hq)
  · exact (lkS _ p hp).symm.trans _ _ _ (lkS _ q hq)
  · exact (lkF hn p hp).symm.trans _ _ _ (lkF hn q hq)
  · exact (lkK hn p hp).symm.trans _ _ _ (lkK hn q hq)

/-- the edge relation -/
abbrev E (u v : Vx n) : Prop := ∃ x, P3 u v x

macro "etac" : tactic => `(tactic| first
  | (apply Relation.EqvGen.rel; apply Exists.intro; ptac)
  | (apply Relation.EqvGen.symm; apply Relation.EqvGen.rel; apply Exists.intro; ptac))

lemma conn_F (hn : 0 < n) (u : Vx n) : Relation.EqvGen E u vF := by
  have c1 : ∀ j : Fin n, Relation.EqvGen E (vI j 1) vF := fun j => by etac
  have c2 : ∀ j : Fin n, Relation.EqvGen E (vI j 2) vF := fun j =>
    Relation.EqvGen.trans _ (vI j 1) _ (by etac) (c1 j)
  have c3 : ∀ j : Fin n, Relation.EqvGen E (vI j 3) vF := fun j => by etac
  (rcases vx_cases u with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl)
  · exact Relation.EqvGen.trans _ _ _ (by etac) (c1 _)
  · exact Relation.EqvGen.trans _ _ _ (by etac) (c2 _)
  · exact Relation.EqvGen.trans _ (vB _ 3) _ (by etac)
      (Relation.EqvGen.trans _ _ _ (by etac) (c3 _))
  · exact Relation.EqvGen.trans _ _ _ (by etac) (c3 _)
  · etac
  · exact c1 _
  · exact c2 _
  · exact c3 _
  · etac
  · exact .refl _
  · exact Relation.EqvGen.trans _ (vI ⟨0, hn⟩ 1) _ (by etac) (c1 _)

@[simp] lemma rotV_B (j : Fin n) (m : Fin 4) : rotV n (vB j m) = vB (finRotate n j) m := rfl
@[simp] lemma rotV_I (j : Fin n) (m : Fin 4) : rotV n (vI j m) = vI (finRotate n j) m := rfl
@[simp] lemma rotV_S (j : Fin n) : rotV n (vS j) = vS (finRotate n j) := rfl
@[simp] lemma rotV_F : rotV n vF = vF := rfl
@[simp] lemma rotV_K : rotV n vK = vK := rfl
@[simp] lemma rotV_symm_B (j : Fin n) (m : Fin 4) :
    (rotV n).symm (vB j m) = vB ((finRotate n).symm j) m := rfl
@[simp] lemma rotV_symm_I (j : Fin n) (m : Fin 4) :
    (rotV n).symm (vI j m) = vI ((finRotate n).symm j) m := rfl
@[simp] lemma rotV_symm_S (j : Fin n) : (rotV n).symm (vS j) = vS ((finRotate n).symm j) := rfl
@[simp] lemma rotV_symm_F : (rotV n).symm vF = vF := rfl
@[simp] lemma rotV_symm_K : (rotV n).symm vK = vK := rfl

lemma gen_rot {a b c : Vx n} (h : Gen n a b c) : Gen n (rotV n a) (rotV n b) (rotV n c) := by
  rw [gen_iff] at h
  obtain ⟨j, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h⟩ := h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    simp only [rotV_B, rotV_I, rotV_S, rotV_F, rotV_K] <;> gtac

lemma gen_rot_symm {a b c : Vx n} (h : Gen n a b c) :
    Gen n ((rotV n).symm a) ((rotV n).symm b) ((rotV n).symm c) := by
  rw [gen_iff] at h
  obtain ⟨j, h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h⟩ := h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    obtain ⟨k, rfl⟩ := (finRotate n).surjective j <;>
    simp only [rotV_symm_B, rotV_symm_I, rotV_symm_S, rotV_symm_F, rotV_symm_K,
      Equiv.symm_apply_apply] <;> gtac

lemma P3.rot {a b c : Vx n} (h : P3 a b c) : P3 (rotV n a) (rotV n b) (rotV n c) := by
  rcases h with h | h | h
  · exact Or.inl (gen_rot h)
  · exact Or.inr (Or.inl (gen_rot h))
  · exact Or.inr (Or.inr (gen_rot h))

lemma P3.rot_symm {a b c : Vx n} (h : P3 a b c) :
    P3 ((rotV n).symm a) ((rotV n).symm b) ((rotV n).symm c) := by
  rcases h with h | h | h
  · exact Or.inl (gen_rot_symm h)
  · exact Or.inr (Or.inl (gen_rot_symm h))
  · exact Or.inr (Or.inr (gen_rot_symm h))

end GoodComplex

open StandardSurfaceConstruction.GoodComplex in
/-- K_n is a good, connected surface complex, invariant under the rotation of the circles -/
theorem knGood : KnGood := by
  intro n hn
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f h i k hik
    obtain ⟨h1, h2, h3⟩ := P3.ne h
    fin_cases i <;> fin_cases k <;> first | rfl | (exfalso; simp_all)
  · intro f h
    have e0 : finRotate 3 0 = 1 := by decide
    have e1 : finRotate 3 1 = 2 := by decide
    have e2 : finRotate 3 2 = 0 := by decide
    show P3 (f (finRotate 3 0)) (f (finRotate 3 1)) (f (finRotate 3 2))
    rw [e0, e1, e2]
    exact P3.cyc h
  · intro f h h'
    have e0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have e1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    change P3 (f (Equiv.swap (0 : Fin 3) 1 0)) (f (Equiv.swap (0 : Fin 3) 1 1))
      (f (Equiv.swap (0 : Fin 3) 1 2)) at h'
    rw [e0, e1, e2] at h'
    exact P3.asym h h'
  · intro a b p q h h'
    exact P3.opp h h'
  · exact cover hn
  · exact link hn
  · exact bd_edge
  · intro a p q h hb
    exact bd_all h hb
  · rintro ⟨i, m⟩ ⟨i', m'⟩ h
    simpa [Kn, vB] using h
  · intro u v
    exact (conn_F hn u).trans _ _ _ (conn_F hn v).symm
  · intro f
    constructor
    · intro h
      exact P3.rot h
    · intro h
      have h' := P3.rot_symm h
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at h'
      exact h'

end StandardSurfaceConstruction

end
