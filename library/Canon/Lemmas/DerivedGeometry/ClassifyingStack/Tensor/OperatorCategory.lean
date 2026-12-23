import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Lift
import Canon.Lemmas.InfinityCat.Operators.Basic

/-!
# Tuples of complexes of comodules form a category of operators

A tuple of complexes of comodules projects to each of its members, the member includes back with
zero at the other positions, and a map into a tuple is the family of its components.  With the
tensor products as transports the tuples are an ordinary category of operators over pointed
finite sets.

## Main results

* `DerivedGeometry.ComoduleTuple.isStronglyCocartesian_projHom`: the projections are cocartesian.
* `DerivedGeometry.ComoduleTuple.isOperatorCategory_toFinPtd`: the category of operators.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.Operators DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

section Multilinear

variable {p : ℕ} {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
  {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)} {N : ComoduleComplex k H}

variable (φ M S N) in
/-- The multilinear map with all values zero. -/
def zeroMultilinear : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule where
  toFun _ := 0
  mem' _ := zero_mem _
  congr' _ := rfl
  map_add' _ _ _ _ _ _ _ := (add_zero _).symm
  map_smul' _ _ _ _ _ := by simp
  d_apply' _ := by simp

theorem isEquivariant_zeroMultilinear : IsEquivariant (zeroMultilinear φ M S N) := fun x E _ => by
  simp [valueOnExpansions, zeroMultilinear]

variable {ψ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {T : Finset (Fin p)}

/-- A multilinear map with its algebra map and its set of inputs replaced by equal ones. -/
def congrInputs (e : φ = ψ) (h : S = T)
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule) :
    MultilinearMap ψ (fun a => (M a).toDGModule) T N.toDGModule :=
  e ▸ h ▸ f

theorem congrInputs_toFun (e : φ = ψ) (h : S = T)
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (x : ∀ a, (M a).toDGModule.Homog) : (congrInputs e h f).toFun x = f.toFun x := by
  subst e h
  rfl

theorem isEquivariant_congrInputs (e : φ = ψ) (h : S = T)
    {f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule} (hf : IsEquivariant f) :
    IsEquivariant (congrInputs e h f) := by
  subst e h
  exact hf

end Multilinear

namespace ComoduleTuple

/-- Maps of tuples agree if their maps of positions and their values agree. -/
theorem hom_ext {X Y : ComoduleTuple k H} {F G : X ⟶ Y} (hI : F.1.indexHom = G.1.indexHom)
    (h : ∀ j x, (F.1.maps j).toFun x = (G.1.maps j).toFun x) : F = G :=
  Subtype.ext (ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _) hI h)

/-- The composite at a position with no crossing among its inputs. -/
theorem comp_toFun {X Y Z : ComoduleTuple k H} (F : X ⟶ Y) (G : Y ⟶ Z) (l : Fin Z.index.card)
    (hc : ∀ a ∈ fibre (F.1.indexHom ≫ G.1.indexHom : X.index ⟶ Z.index) l,
      ∀ b ∈ fibre (F.1.indexHom ≫ G.1.indexHom : X.index ⟶ Z.index) l,
        ¬ Crosses F.1.indexHom a b)
    (x : ∀ a, (X.obj a).toDGModule.Homog) :
    ((F ≫ G).1.maps l).toFun x = (G.1.maps l).toFun (MultilinearMap.values F.1.maps x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (G.1.maps l).toFun _ = _
  rw [crossing_eq_zero _ hc, Int.negOnePow_zero, Units.val_one, one_smul]

/-- A tuple of complexes at the positions `1, …, n`. -/
abbrev tup {n : ℕ} (M : Fin n → ComoduleComplex k H) : ComoduleTuple k H :=
  ⟨FinPtd.of n, M⟩

/-- An object over `{*, 1}` is a single complex. -/
theorem exists_eq_single {X : ComoduleTuple k H}
    (hX : (toFinPtd k H).obj X = FinPtd.of 1) : ∃ M, X = single M := by
  obtain ⟨⟨m⟩, o⟩ := X
  obtain rfl : m = 1 := congrArg ULift.down hX
  exact ⟨o (0 : Fin 1), congrArg (ComoduleTuple.mk _) (funext fun j => by
    rw [Subsingleton.elim (α := Fin 1) j 0])⟩

variable {n : ℕ} (M : Fin n → ComoduleComplex k H) (i : Fin n)

theorem fibre_rho (j : Fin 1) : fibre (FinPtd.rho.{u} n i) j = {i} := by
  ext a
  rw [mem_fibre, Finset.mem_singleton]
  refine ⟨fun h => by_contra fun hai => ?_, fun h => ?_⟩
  · simp [FinPtd.rho, hai] at h
  · simp [FinPtd.rho, h, Subsingleton.elim j 0]

/-- The pointed map that sends the point to position `i`. -/
abbrev inclAt : FinPtd.of.{u} 1 ⟶ FinPtd.of n :=
  fun _ => some i

/-- The projection of a tuple to a member. -/
def projHom : tup M ⟶ single (M i) :=
  ⟨{ algHom := 𝟙 _
     indexHom := FinPtd.rho.{u} n i
     maps := fun j => MultilinearMap.proj _ i _ (fibre_rho i j) },
    fun j => isEquivariant_proj i (fibre_rho i j)⟩

open Classical in
/-- The member at position `i` with zero at the other positions. -/
def inclHom : single (M i) ⟶ tup M :=
  ⟨{ algHom := 𝟙 _
     indexHom := inclAt i
     maps := fun j => if h : j = i then by
         subst h
         exact MultilinearMap.proj (fun _ : Fin 1 => (M j).toDGModule) 0 _ (by
           ext a
           rw [mem_fibre, Finset.mem_singleton]
           exact iff_of_true rfl (Subsingleton.elim (α := Fin 1) a 0))
       else zeroMultilinear _ _ _ _ },
    fun j => by
      dsimp only
      split_ifs with h
      · subst h
        exact isEquivariant_proj (M := fun _ : Fin 1 => M j) (S := _) 0 _
      · exact isEquivariant_zeroMultilinear⟩

theorem inclHom_toFun_self (x : ∀ a, ((single (M i)).obj a).toDGModule.Homog) :
    ((inclHom M i).1.maps i).toFun x = (x (0 : Fin 1)).val := by
  dsimp only [inclHom]
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem values_inclHom_self (x : ∀ a, ((single (M i)).obj a).toDGModule.Homog) :
    MultilinearMap.values (inclHom M i).1.maps x i = x (0 : Fin 1) := by
  refine DGModule.Homog.ext ?_ (inclHom_toFun_self M i x)
  exact (Finset.sum_congr (show fibre (inclAt.{u} i) i = ({0} : Finset (Fin 1)) by
    ext a
    rw [mem_fibre, Finset.mem_singleton]
    exact iff_of_true rfl (Subsingleton.elim (α := Fin 1) a 0)) fun _ _ => rfl).trans
      (Finset.sum_singleton (fun b : Fin 1 => (x b).degree) 0)

theorem values_projHom (x : ∀ a, ((tup M).obj a).toDGModule.Homog) (j : Fin 1) :
    MultilinearMap.values (projHom M i).1.maps x j = x i := by
  refine DGModule.Homog.ext ?_ rfl
  exact (Finset.sum_congr (fibre_rho.{u} i j) fun _ _ => rfl).trans
    (Finset.sum_singleton (fun b : Fin n => (x b).degree) i)

theorem crosses_false_of_single {m : FinPtd.{u}} (α : FinPtd.of.{u} 1 ⟶ m) (a b : Fin 1) :
    ¬ Crosses α a b := fun h => lt_irrefl a ((Subsingleton.elim b a) ▸ h.1)

/-- Including a member and projecting to it is the identity. -/
theorem inclHom_projHom : inclHom M i ≫ projHom M i = 𝟙 (single (M i)) := by
  refine hom_ext (funext fun a => ?_) fun j x => ?_
  · change (some i).bind (FinPtd.rho.{u} n i) = some a
    simp [FinPtd.rho, Subsingleton.elim a (0 : Fin 1)]
  refine (comp_toFun (inclHom M i) (projHom M i) j
    (fun a _ b _ => crosses_false_of_single _ a b) x).trans ?_
  change (MultilinearMap.values (inclHom M i).1.maps x i).val = (x j).val
  rw [values_inclHom_self, Subsingleton.elim (α := Fin 1) j 0]

variable {M i}

/-- A map that only sees position `i` factors through the projection. -/
theorem projHom_inclHom_comp {Z : ComoduleTuple k H} (φ' : tup M ⟶ Z)
    (h : ∀ a, a ≠ i → φ'.1.indexHom a = none) : projHom M i ≫ inclHom M i ≫ φ' = φ' := by
  have hI : (FinPtd.rho.{u} n i ≫ inclAt i ≫ φ'.1.indexHom : FinPtd.of.{u} n ⟶ Z.index) =
      φ'.1.indexHom := funext fun a => by
    change (FinPtd.rho.{u} n i a).bind (fun _ => (some i).bind φ'.1.indexHom) = φ'.1.indexHom a
    by_cases ha : a = i
    · simp [FinPtd.rho, ha]
    · simp [FinPtd.rho, ha, h a ha]
  refine hom_ext hI fun l x => ?_
  have hmem : ∀ a ∈ fibre φ'.1.indexHom l, a = i := fun a ha => by_contra fun hai =>
    Option.some_ne_none l ((mem_fibre.1 ha).symm.trans (h a hai))
  refine (comp_toFun (projHom M i) (inclHom M i ≫ φ') l ?_ x).trans
    ((comp_toFun (inclHom M i) φ' l (fun a _ b _ => crosses_false_of_single _ a b) _).trans ?_)
  · intro a ha b hb hab
    have key : ∀ c, c ∈ fibre (FinPtd.rho.{u} n i ≫ inclAt i ≫ φ'.1.indexHom :
        FinPtd.of.{u} n ⟶ Z.index) l → c = i :=
      fun c hc => hmem c (hI ▸ hc)
    exact (ne_of_lt hab.1) ((key a ha).trans (key b hb).symm)
  · refine (φ'.1.maps l).congr' fun a ha => ?_
    obtain rfl := hmem a ha
    exact (values_inclHom_self M a _).trans (values_projHom M a x 0)

variable (M i)

/-- The projection to a member is strongly cocartesian. -/
theorem isStronglyCocartesian_projHom :
    (toFinPtd k H).IsStronglyCocartesian (FinPtd.rho.{u + 1} n i) (projHom M i) where
  toIsHomLift := IsHomLift.map (toFinPtd k H) (projHom M i)
  universal_property' {Z} g φ' hlift := by
    have hφ' : φ'.1.indexHom = FinPtd.rho.{u + 1} n i ≫ g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H) (tup M) Z
        (FinPtd.rho.{u + 1} n i ≫ g) φ' hlift).symm
    have hnone : ∀ a : Fin n, a ≠ i → φ'.1.indexHom a = none := fun a ha => by
      rw [hφ']
      change (FinPtd.rho.{u + 1} n i a).bind g = none
      simp [FinPtd.rho, ha]
    have hg : (toFinPtd k H).map (inclHom M i ≫ φ') = g := funext fun a => by
      change (some i).bind φ'.1.indexHom = g a
      rw [Option.bind_some, hφ']
      change (FinPtd.rho.{u + 1} n i i).bind g = g a
      simp [FinPtd.rho, Subsingleton.elim (α := Fin 1) a 0]
    refine ⟨inclHom M i ≫ φ', ⟨?_, projHom_inclHom_comp φ' hnone⟩, ?_⟩
    · rw [← hg]
      exact IsHomLift.map (toFinPtd k H) _
    · rintro χ ⟨-, rfl⟩
      rw [← Category.assoc, inclHom_projHom, Category.id_comp]

/-- Maps into a tuple are the families of their components. -/
theorem existsUnique_comp_projHom {b : ComoduleTuple k H}
    (φ : b.index ⟶ FinPtd.of.{u} n) (f : ∀ i, b ⟶ single (M i))
    (hf : ∀ i, (f i).1.indexHom = φ ≫ FinPtd.rho.{u} n i) :
    ∃! h : b ⟶ tup M, h.1.indexHom = φ ∧ ∀ i, h ≫ projHom M i = f i := by
  have hfib : ∀ j, fibre (f j).1.indexHom (0 : Fin 1) = fibre φ j := fun j => by
    ext a
    rw [mem_fibre, mem_fibre, hf j]
    change (φ a).bind (FinPtd.rho.{u} n j) = some 0 ↔ _
    cases φ a with
    | none => simp
    | some c => by_cases hc : c = j <;> simp [FinPtd.rho, hc]
  have hcross : ∀ (h : b ⟶ tup M), h.1.indexHom = φ → ∀ (i : Fin n) (j : Fin 1) (x),
      ((h ≫ projHom M i).1.maps j).toFun x = (h.1.maps i).toFun x := fun h hh i j x => by
    refine (comp_toFun h (projHom M i) j (fun a ha c hc hac => ?_) x).trans ?_
    rotate_left
    · rfl
    · obtain ⟨-, l, l', hl, hl', hlt⟩ := hac
      have key : ∀ a, a ∈ fibre (h.1.indexHom ≫ FinPtd.rho.{u} n i : b.index ⟶ FinPtd.of 1) j →
          h.1.indexHom a = some i := fun a ha => by
        have ha' : (h.1.indexHom a).bind (FinPtd.rho.{u} n i) = some j := mem_fibre.1 ha
        obtain ⟨e, he, he'⟩ := Option.bind_eq_some_iff.1 ha'
        by_cases hei : e = i
        · rw [he, hei]
        · simp [FinPtd.rho, hei] at he'
      obtain rfl := Option.some_injective _ (hl.symm.trans (key a ha))
      obtain rfl := Option.some_injective _ (hl'.symm.trans (key c hc))
      exact lt_irrefl _ hlt
  refine ⟨⟨{ algHom := 𝟙 _
             indexHom := φ
             maps := fun j => congrInputs
               (congrArg (fun a => a.hom) (groundAlgebra_hom_ext (f j).1.algHom (𝟙 _))) (hfib j)
               ((f j).1.maps (0 : Fin 1)) },
    fun j => isEquivariant_congrInputs _ (hfib j) ((f j).2 (0 : Fin 1))⟩,
    ⟨rfl, fun i => hom_ext (hf i).symm fun j x => ?_⟩, ?_⟩
  · refine (hcross _ rfl i j x).trans ?_
    rw [Subsingleton.elim (α := Fin 1) j 0]
    exact congrInputs_toFun _ (hfib i) _ x
  · rintro h ⟨hφ, hh⟩
    refine hom_ext hφ fun j x => ?_
    refine ((hcross h hφ j 0 x).symm.trans ?_).trans (congrInputs_toFun _ (hfib j) _ x).symm
    rw [hh j]

variable (k H) in
/-- Tuples of complexes of comodules are a category of operators. -/
theorem isOperatorCategory_toFinPtd : IsOperatorCategory (toFinPtd k H) where
  exists_lift a _ φ := exists_isStronglyCocartesian a φ
  exists_tuple {n} x hx := by
    choose M hM using fun i => exists_eq_single (hx i)
    obtain rfl := funext hM
    exact ⟨tup M, fun i => projHom M i, rfl, fun i => isStronglyCocartesian_projHom M i⟩
  existsUnique_components {n a x} π ha hπ b φ f hf := by
    obtain ⟨⟨m⟩, M⟩ := a
    obtain rfl : m = n := congrArg ULift.down ha
    have hp := fun i => isStronglyCocartesian_projHom M i
    have hπ' : ∀ i, (toFinPtd k H).IsStronglyCocartesian (FinPtd.rho.{u + 1} m i) (π i) := hπ
    choose u hul hu using fun i =>
      show ∃ u : x i ⟶ single (M i), (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) u ∧
          π i ≫ u = projHom M i by
        have := hπ' i
        have := (hp i).toIsHomLift
        exact ⟨_, Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H)
            (FinPtd.rho.{u + 1} m i) (π i) (g := 𝟙 _) (Category.comp_id _).symm (projHom M i),
          Functor.IsStronglyCocartesian.fac (toFinPtd k H) (FinPtd.rho.{u + 1} m i) (π i)
            (g := 𝟙 _) (Category.comp_id _).symm (projHom M i)⟩
    choose v hvl hv using fun i =>
      show ∃ v : single (M i) ⟶ x i, (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) v ∧
          projHom M i ≫ v = π i by
        have := hp i
        have := (hπ' i).toIsHomLift
        exact ⟨_, Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H)
            (FinPtd.rho.{u + 1} m i) (projHom M i) (g := 𝟙 _) (Category.comp_id _).symm (π i),
          Functor.IsStronglyCocartesian.fac (toFinPtd k H) (FinPtd.rho.{u + 1} m i) (projHom M i)
            (g := 𝟙 _) (Category.comp_id _).symm (π i)⟩
    have huv : ∀ i, u i ≫ v i = 𝟙 (x i) := fun i => by
      have := hπ' i
      have := hul i
      have := hvl i
      have : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (𝟙 (x i)) :=
        IsHomLift.id (IsHomLift.codomain_eq (toFinPtd k H) (FinPtd.rho.{u + 1} m i) (π i))
      refine Functor.IsStronglyCocartesian.ext (toFinPtd k H) (FinPtd.rho.{u + 1} m i) (π i)
        (g := 𝟙 _) ?_
      rw [reassoc_of% hu i, hv i, Category.comp_id]
    obtain ⟨h, ⟨hh₁, hh₂⟩, huniq⟩ := existsUnique_comp_projHom M φ (fun i => f i ≫ u i) fun i => by
      have := hf i
      have := hul i
      have hlift : (toFinPtd k H).IsHomLift ((φ ≫ FinPtd.rho.{u + 1} m i) ≫ 𝟙 _) (f i ≫ u i) :=
        inferInstance
      rw [Category.comp_id] at hlift
      exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H) b (single (M i))
        (φ ≫ FinPtd.rho.{u + 1} m i) (f i ≫ u i) hlift).symm
    refine ⟨h, ⟨hh₁ ▸ IsHomLift.map (toFinPtd k H) h, fun i => ?_⟩, ?_⟩
    · rw [← hv i, reassoc_of% hh₂ i, huv i, Category.comp_id]
    · rintro h' ⟨hl, hh'⟩
      refine huniq h' ⟨(@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H) b (tup M) φ h' hl).symm,
        fun i => ?_⟩
      rw [← hu i, ← Category.assoc, hh' i]

end ComoduleTuple

end DerivedGeometry
