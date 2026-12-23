import Canon.Lemmas.DerivedGeometry.SingularSupport.KilledByShiftedEndomorphism

/-!
# Koszul objects generate the objects with prescribed support

Let finitely many natural maps `θ i : 𝟭 ⟶ shiftFunctor C (d i)` act on a triangulated category
and let `S` be a class of objects, say compact generators. Iterating cones of the `θ i` on
members of `S` gives Koszul objects. They are killed by powers of the `θ i`; they lie in every
triangulated subcategory containing `S`; and an object on whose maps out of `S` the `θ i` are
locally nilpotent receives no map from `S` as soon as it receives none from them. With the
`θ i` cutting out a conical closed subset, this says that coherent objects with that singular
support generate the ind-coherent ones with that singular support.

* `CategoryTheory.ShiftedEndomorphism.koszulObjects`: the iterated cones.
* `CategoryTheory.ShiftedEndomorphism.killed_of_koszulObjects`: they are killed.
* `CategoryTheory.ShiftedEndomorphism.eq_zero_of_forall_koszulObjects`: they generate.
-/

namespace CategoryTheory.ShiftedEndomorphism

open Category Limits Pretriangulated

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- An object isomorphic to some shift of `K`. -/
def IsShiftOf (K Y : C) : Prop := ∃ n : ℤ, Nonempty (Y ≅ K⟦n⟧)

/-- A shift of a shift of `K` is a shift of `K`. -/
lemma IsShiftOf.shift {K Y : C} (h : IsShiftOf K Y) (m : ℤ) : IsShiftOf K (Y⟦m⟧) := by
  obtain ⟨n, ⟨e⟩⟩ := h
  exact ⟨n + m, ⟨(shiftFunctor C m).mapIso e ≪≫ ((shiftFunctorAdd C n m).app K).symm⟩⟩

/-- The first power is the map itself, up to the identification `1 * a = a`. -/
lemma power_one {a : ℤ} (η : 𝟭 C ⟶ shiftFunctor C a) (X : C) :
    power η 1 X = η.app X ≫
      (eqToIso (congrArg (shiftFunctor C) (show a = ((1 : ℕ) : ℤ) * a by simp))).hom.app X := by
  have h : ∀ (m₀ c : ℤ) (hm : m₀ = 0) (hc : a + m₀ = c),
      (ShiftedHom.mk₀ m₀ hm (𝟙 X)).comp (η.app X) hc =
        η.app X ≫ (eqToIso (congrArg (shiftFunctor C) (show a = c by omega))).hom.app X := by
    intro m₀ c hm hc
    subst hm
    obtain rfl : c = a := by omega
    rw [ShiftedHom.mk₀_id_comp _ rfl]
    simp
  exact h _ _ _ _

variable [Preadditive C]

/-- The objects on whose maps into shifts of `K` the powers of `η` act locally nilpotently. -/
def locallyKilled {a : ℤ} (η : 𝟭 C ⟶ shiftFunctor C a) (K : C) : ObjectProperty C :=
  fun c => ∀ Y, IsShiftOf K Y → ∀ f : c ⟶ Y, ∃ p, f ≫ power η p Y = 0

variable {a : ℤ} {η : 𝟭 C ⟶ shiftFunctor C a}

section Shift

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Local nilpotence is stable under shifts of the source. -/
lemma locallyKilled_shift
    (hη : ∀ s : ℤ, ∃ c : shiftFunctor C a ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C a,
      ∀ X : C, η.app (X⟦s⟧) = (η.app X)⟦s⟧' ≫ c.hom.app X)
    {K c : C} (hc : locallyKilled η K c) (s : ℤ) : locallyKilled η K (c⟦s⟧) := by
  intro Y hY f
  let ε : Y⟦-s⟧⟦s⟧ ≅ Y := (shiftEquiv C s).counitIso.app Y
  obtain ⟨g, hg⟩ := (shiftFunctor C s).map_surjective (f ≫ ε.inv)
  obtain ⟨p, hp⟩ := hc _ (hY.shift (-s)) g
  obtain ⟨e, he⟩ := exists_power_shift η (hη s) p
  refine ⟨p, ?_⟩
  rw [show f = g⟦s⟧' ≫ ε.hom by rw [hg, assoc, ε.inv_hom_id, comp_id], assoc, comp_power, he]
  rw [assoc, ← Functor.map_comp_assoc, hp, Functor.map_zero, zero_comp]

/-- Local nilpotence is closed under extensions of the source. -/
lemma locallyKilled_ext₂ [HasZeroObject C] [Pretriangulated C]
    (hη : ∀ s : ℤ, ∃ c : shiftFunctor C a ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C a,
      ∀ X : C, η.app (X⟦s⟧) = (η.app X)⟦s⟧' ≫ c.hom.app X)
    {K : C} (T : Triangle C) (hT : T ∈ distTriang C) (h₁ : locallyKilled η K T.obj₁)
    (h₃ : locallyKilled η K T.obj₃) : locallyKilled η K T.obj₂ := by
  intro Y hY f
  obtain ⟨p, hp⟩ := h₁ Y hY (T.mor₁ ≫ f)
  rw [assoc] at hp
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT _ hp
  obtain ⟨q, hq⟩ := h₃ _ (hY.shift _) g
  obtain ⟨e, he⟩ := exists_power_shift η (hη ((p : ℤ) * a)) q
  refine ⟨p + q, ?_⟩
  rw [power_add, ShiftedHom.comp, reassoc_of% hg,
    show (power η q Y)⟦(p : ℤ) * a⟧' = power η q (Y⟦(p : ℤ) * a⟧) ≫ e.inv.app Y by
      rw [he, assoc, Iso.hom_inv_id_app]; exact (comp_id _).symm]
  simp [reassoc_of% hq]

/-- If `η` is locally nilpotent on maps from `c` to shifts of `K`, and nothing nonzero maps from
the cone of `η` at `c` to them, then nothing nonzero maps from `c` to them. -/
lemma eq_zero_of_cone [HasZeroObject C] [Pretriangulated C]
    (hη : ∀ s : ℤ, ∃ c : shiftFunctor C a ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C a,
      ∀ X : C, η.app (X⟦s⟧) = (η.app X)⟦s⟧' ≫ c.hom.app X)
    {K c Z : C} {g : c⟦a⟧ ⟶ Z} {h : Z ⟶ c⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (η.app c) g h ∈ distTriang C) (hc : locallyKilled η K c)
    (hZ : ∀ Y, IsShiftOf K Y → ∀ φ : Z ⟶ Y, φ = 0) {Y : C} (hY : IsShiftOf K Y) (f : c ⟶ Y) :
    f = 0 := by
  have key : ∀ {Y : C}, IsShiftOf K Y → ∀ f : c ⟶ Y, f ≫ η.app Y = 0 → f = 0 := by
    intro Y hY f hf
    have hf' : η.app c ≫ f⟦a⟧' = 0 := ((η.naturality f).symm).trans hf
    obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₂ _ hT (f⟦a⟧' ) hf'
    apply (shiftFunctor C a).map_injective
    rw [Functor.map_zero]
    exact hφ.trans (by rw [hZ _ (hY.shift a) φ]; exact comp_zero)
  obtain ⟨p, hp⟩ := hc Y hY f
  induction p with
  | zero => simpa [power, ShiftedHom.mk₀] using hp
  | succ p ih =>
    refine ih (key (hY.shift _) _ ?_)
    obtain ⟨e, he⟩ := hη ((p : ℤ) * a)
    have h₀ : f ≫ power η p Y ≫ (η.app Y)⟦(p : ℤ) * a⟧' = 0 := by
      rw [← cancel_mono ((shiftFunctorAdd' C a ((p : ℤ) * a) _ rfl).inv.app Y)]
      rw [← cancel_mono ((eqToIso (congrArg (shiftFunctor C) (show a + (p : ℤ) * a =
        ((p + 1 : ℕ) : ℤ) * a by push_cast; ring))).hom.app Y)]
      simpa [power, ShiftedHom.comp, shiftFunctorAdd'] using hp
    rw [he, assoc]
    simp [reassoc_of% h₀]

end Shift

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {ι : Type*} {d : ι → ℤ} (θ : (i : ι) → 𝟭 C ⟶ shiftFunctor C (d i))

/-- The iterated cones of the `θ i`, `i` running through a list, on the members of `S`. -/
def koszulObjects (S : ObjectProperty C) : List ι → ObjectProperty C
  | [] => S
  | i :: l => fun Z => ∃ (c : C) (_ : koszulObjects S l c) (g : c⟦d i⟧ ⟶ Z)
      (h : Z ⟶ c⟦(1 : ℤ)⟧), Triangle.mk ((θ i).app c) g h ∈ distTriang C

/-- Every member of `S` has a Koszul object for every list. -/
lemma exists_koszulObjects {S : ObjectProperty C} (hS : ∃ c, S c) (l : List ι) :
    ∃ Z, koszulObjects θ S l Z := by
  induction l with
  | nil => exact hS
  | cons i l ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle ((θ i).app c)
    exact ⟨Z, c, hc, g, h, hT⟩

/-- Koszul objects lie in every triangulated subcategory containing `S`: they are compact, or
coherent, when the members of `S` are. -/
lemma koszulObjects_le {S Q : ObjectProperty C} [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (hS : S ≤ Q) (l : List ι) : koszulObjects θ S l ≤ Q := by
  induction l with
  | nil => exact hS
  | cons i l ih =>
    rintro Z ⟨c, hc, g, h, hT⟩
    exact Q.ext_of_isTriangulatedClosed₃ _ hT (ih _ hc) (Q.le_shift (d i) _ (ih _ hc))

/-- A Koszul object is killed by a power of each member of its list, provided each member
commutes with shifts, and with the shift by its own degree up to a sign. -/
lemma killed_of_koszulObjects (S : ObjectProperty C)
    (hθ : ∀ (i : ι) (s : ℤ), ∃ c : shiftFunctor C (d i) ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C (d i),
      ∀ X : C, (θ i).app (X⟦s⟧) = ((θ i).app X)⟦s⟧' ≫ c.hom.app X)
    (hself : ∀ (i : ι) (X : C), ∃ u : ℤˣ, (θ i).app (X⟦d i⟧) = u • ((θ i).app X)⟦d i⟧' )
    (l : List ι) {Z : C} (hZ : koszulObjects θ S l Z) :
    killed (fun i : { i // i ∈ l } => θ i.1) Z := by
  induction l generalizing Z with
  | nil => exact fun ⟨i, hi⟩ => absurd hi (List.not_mem_nil)
  | cons i l ih =>
    obtain ⟨c, hc, g, h, hT⟩ := hZ
    rintro ⟨j, hj⟩
    by_cases hij : j = i
    · subst hij
      have hg : g ≫ (θ j).app Z = 0 := by
        obtain ⟨u, hu⟩ := hself j c
        have hn : g ≫ (θ j).app Z = (θ j).app (c⟦d j⟧) ≫ g⟦d j⟧' := (θ j).naturality g
        rw [hn, hu, Linear.units_smul_comp, ← Functor.map_comp,
          show (θ j).app c ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero,
          smul_zero]
      obtain ⟨w, hw⟩ : ∃ w : c⟦(1 : ℤ)⟧ ⟶ Z⟦d j⟧, (θ j).app Z = h ≫ w :=
        Triangle.yoneda_exact₃ _ hT ((θ j).app Z) hg
      have hh : h ≫ (θ j).app (c⟦(1 : ℤ)⟧) = 0 := by
        obtain ⟨e, he⟩ := hθ j 1
        rw [he, ← assoc, show h ≫ ((θ j).app c)⟦(1 : ℤ)⟧' = 0 from
          comp_distTriang_mor_zero₃₁ _ hT, zero_comp]
      have h₂ : (θ j).app Z ≫ ((θ j).app Z)⟦d j⟧' = 0 := by
        obtain ⟨u, hu⟩ := hself j Z
        have hn : w ≫ (θ j).app (Z⟦d j⟧) = (θ j).app (c⟦(1 : ℤ)⟧) ≫ w⟦d j⟧' :=
          (θ j).naturality w
        have h₁ : (θ j).app Z ≫ (θ j).app (Z⟦d j⟧) = 0 := by
          rw [hw, assoc, hn, ← assoc, hh, zero_comp]
        rw [hu, Linear.comp_units_smul] at h₁
        rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using h₁
      refine ⟨1 + 1, ?_⟩
      rw [power_add, power_one, ShiftedHom.comp, assoc, Functor.map_comp, assoc,
        ← ((eqToIso (congrArg (shiftFunctor C) (show d j = ((1 : ℕ) : ℤ) * d j by simp))).hom
          ).naturality_assoc, reassoc_of% h₂, zero_comp]
    · have hjl : j ∈ l := (List.mem_cons.1 hj).resolve_left hij
      let P : ObjectProperty C := killed (fun _ : Unit => θ j)
      have hP : ∀ X, killed (fun i : { i // i ∈ l } => θ i.1) X → P X :=
        fun X hX _ => hX ⟨j, hjl⟩
      have := killed_isTriangulated (fun _ : Unit => θ j) fun _ => hθ j
      have : P.IsClosedUnderIsomorphisms := inferInstance
      exact P.ext_of_isTriangulatedClosed₃ _ hT (hP _ (ih hc))
        (P.le_shift (d i) _ (hP _ (ih hc))) ()

/-- Koszul objects detect the objects on which the members are locally nilpotent: if no nonzero
map goes from a Koszul object to a shift of such an object, none goes from a member of `S`. -/
theorem eq_zero_of_forall_koszulObjects {S : ObjectProperty C}
    (hθ : ∀ (i : ι) (s : ℤ), ∃ c : shiftFunctor C (d i) ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C (d i),
      ∀ X : C, (θ i).app (X⟦s⟧) = ((θ i).app X)⟦s⟧' ≫ c.hom.app X)
    {K : C} (l : List ι) (hK : ∀ i ∈ l, S ≤ locallyKilled (θ i) K)
    (hZ : ∀ Z, koszulObjects θ S l Z → ∀ Y, IsShiftOf K Y → ∀ φ : Z ⟶ Y, φ = 0)
    {c : C} (hc : S c) {Y : C} (hY : IsShiftOf K Y) (f : c ⟶ Y) : f = 0 := by
  induction l generalizing c Y with
  | nil => exact hZ c hc Y hY f
  | cons i l ih =>
    refine ih (fun j hj => hK j (List.mem_cons_of_mem i hj)) (fun b hb Y hY φ => ?_) hc hY f
    have hlk : ∀ (l : List ι) (b : C), koszulObjects θ S l b → locallyKilled (θ i) K b := by
      intro l
      induction l with
      | nil => exact fun b hb => hK i (List.mem_cons_self ..) b hb
      | cons j l ihl =>
        rintro b ⟨b', hb', g, h, hT⟩
        exact locallyKilled_ext₂ (hθ i) _ (rot_of_distTriang _ hT)
          (locallyKilled_shift (hθ i) (ihl _ hb') _) (locallyKilled_shift (hθ i) (ihl _ hb') _)
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle ((θ i).app b)
    exact eq_zero_of_cone (hθ i) hT (hlk l b hb) (hZ Z ⟨b, hb, g, h, hT⟩) hY φ

/-- An object on which the members are locally nilpotent receives no nonzero map from `S` if it
receives none from the killed objects of a triangulated subcategory `Q` containing `S`: with `Q`
the coherent objects, the coherent objects with the given support generate. -/
theorem eq_zero_of_forall_killed {S Q : ObjectProperty C} [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (hS : S ≤ Q)
    (hθ : ∀ (i : ι) (s : ℤ), ∃ c : shiftFunctor C (d i) ⋙ shiftFunctor C s ≅
        shiftFunctor C s ⋙ shiftFunctor C (d i),
      ∀ X : C, (θ i).app (X⟦s⟧) = ((θ i).app X)⟦s⟧' ≫ c.hom.app X)
    (hself : ∀ (i : ι) (X : C), ∃ u : ℤˣ, (θ i).app (X⟦d i⟧) = u • ((θ i).app X)⟦d i⟧' )
    {K : C} (l : List ι) (hl : ∀ i, i ∈ l) (hK : ∀ i, S ≤ locallyKilled (θ i) K)
    (hZ : ∀ Z, Q Z → killed θ Z → ∀ Y, IsShiftOf K Y → ∀ φ : Z ⟶ Y, φ = 0)
    {c : C} (hc : S c) {Y : C} (hY : IsShiftOf K Y) (f : c ⟶ Y) : f = 0 :=
  eq_zero_of_forall_koszulObjects θ hθ l (fun i _ => hK i)
    (fun Z hZl => hZ Z (koszulObjects_le θ hS l _ hZl) fun i =>
      killed_of_koszulObjects θ S hθ hself l hZl ⟨i, hl i⟩) hc hY f

end CategoryTheory.ShiftedEndomorphism
