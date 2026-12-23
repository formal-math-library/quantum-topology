import Canon.InfinityCat.Dualisable
import Canon.InfinityCat.Models.DeloopFamilies
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.ExactPairing
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.Operators.ZeroMorphisms

/-!
# Tests for dualisable objects

An abelian monoid `A` is a symmetric monoidal category with only identities, the tensor product
being the addition: its dualisable objects are the elements with an inverse.  Every symmetric
monoidal infinity-category has a dualisable object, its unit, and in the types with the cartesian
product the empty type is not dualisable.  When the natural numbers are given zero morphisms
between any two of them, `1` has evaluations and coevaluations with every object, but their
triangle composites are zero, so it has no dual.  In general dualisability is having a dual in
the symmetric monoidal homotopy category.
-/

namespace InfinityCat.DualisableTests

universe u

open CategoryTheory SSet Simplicial

section Nerves

variable (C : Type u) [Category.{0} C]

/-- The homotopy category of a nerve, read as the category. -/
def toCategory : ((truncation 2).obj (nerve C)).HomotopyCategory ⥤ C :=
  Truncated.HomotopyCategory.lift (fun v => nerveEquiv v)
    (fun e => nerve.homEquiv (Edge.ofTruncated e))
    (fun v => nerve.homEquiv_id v)
    (fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated h))

/-- The class of an edge is sent to its arrow. -/
theorem toCategory_map_homMk {v w : ((truncation 2).obj (nerve C)).obj
    (Opposite.op ⟨⦋0⦌, by decide⟩)} (e : Truncated.Edge v w) :
    (toCategory C).map (Truncated.HomotopyCategory.homMk e) =
      nerve.homEquiv (Edge.ofTruncated e) := by
  unfold toCategory
  erw [Truncated.HomotopyCategory.lift_map_homMk]
  exact fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated (X := nerve C) h)

/-- A functor to pointed finite sets induces its index functor. -/
theorem toCategory_comp {P : C ⥤ FinPtd.{u}} :
    toCategory C ⋙ P = homotopyIndex (nerveMap P) :=
  Truncated.HomotopyCategory.functor_ext (fun _ => rfl) fun v w e => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Eq.trans (congrArg P.map (toCategory_map_homMk C e)) ?_
    unfold homotopyIndex
    rw [Truncated.HomotopyCategory.lift_map_homMk]
    case map_comp =>
      exact fun h => nerve.homEquiv_comp
        ((Edge.CompStruct.ofTruncated (X := nerve C) h).map (nerveMap P))
    obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective (α := C) v
    obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (α := C) w
    subst ha hb
    obtain ⟨f, hf⟩ := nerve.homEquiv.symm.surjective (Edge.ofTruncated e)
    erw [← hf]
    exact (congrArg P.map (nerve.homEquiv.apply_symm_apply f)).trans
      (nerve.homEquiv_edgeMk_map_nerveMap f P).symm

/-- The category, read in the homotopy category of its nerve. -/
def ofCategory : C ⥤ ((truncation 2).obj (nerve C)).HomotopyCategory where
  obj a := Truncated.HomotopyCategory.mk (nerveEquiv.symm a)
  map f := Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated
  map_id a := by
    rw [nerve.edgeMk_id]
    exact Truncated.HomotopyCategory.homMk_id _
  map_comp f g := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (Truncated.HomotopyCategory.homMk_comp_homMk h.toTruncated).symm

/-- Reading a category in the homotopy category of its nerve and back changes nothing. -/
theorem ofCategory_toCategory : ofCategory C ⋙ toCategory C = 𝟭 C :=
  CategoryTheory.Functor.ext (fun _ => nerveEquiv.apply_symm_apply _) fun a b f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (toCategory_map_homMk C _).trans (nerve.homEquiv_edgeMk f)

/-- Reading the homotopy category of a nerve as the category and back changes nothing. -/
theorem toCategory_ofCategory : toCategory C ⋙ ofCategory C = 𝟭 _ :=
  Truncated.HomotopyCategory.functor_ext
    (fun v => congrArg Truncated.HomotopyCategory.mk (nerveEquiv.symm_apply_apply v))
    fun v w e => by
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective (α := C) v
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective (α := C) w
      obtain ⟨f, hf⟩ := nerve.homEquiv.symm.surjective (Edge.ofTruncated e)
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      refine (congrArg (ofCategory C).map (toCategory_map_homMk C e)).trans ?_
      rw [← hf]
      refine (congrArg (fun g => Truncated.HomotopyCategory.homMk (nerve.edgeMk g).toTruncated)
        (nerve.homEquiv.apply_symm_apply f)).trans ?_
      exact congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext (congrArg Edge.edge hf))

instance : (toCategory C).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (toCategory C) (ofCategory C)
    (eqToIso (toCategory_ofCategory C).symm)
    (eqToIso (ofCategory_toCategory C))).isEquivalence_functor

/-- An arrow of the homotopy category is cocartesian as soon as its arrow of the category is. -/
theorem isStronglyCocartesian_of_toCategory {P : C ⥤ FinPtd.{u}} {R S : FinPtd.{u}} (f : R ⟶ S)
    {a b : ((truncation 2).obj (nerve C)).HomotopyCategory} (φ : a ⟶ b)
    (h₀ : (toCategory C ⋙ P).IsHomLift f φ)
    (h : P.IsStronglyCocartesian f ((toCategory C).map φ)) :
    (toCategory C ⋙ P).IsStronglyCocartesian f φ := by
  refine { toIsHomLift := h₀, universal_property' := fun {c} g φ' hφ' => ?_ }
  have hl := isHomLift_map_of_comp (toCategory C) P (f ≫ g) φ'
  obtain ⟨χ, ⟨hχ, he⟩, huniq⟩ :=
    @Functor.IsStronglyCocartesian.universal_property _ _ _ _ P _ _ _ _ f _ h _ _ g _ rfl
      ((toCategory C).map φ') hl
  refine ⟨(toCategory C).preimage χ, ⟨?_, (toCategory C).map_injective ?_⟩,
    fun χ' ⟨h₁, h₂⟩ => (toCategory C).map_injective ?_⟩
  · refine IsHomLift.of_fac _ _ _ (IsHomLift.domain_eq P g χ) (IsHomLift.codomain_eq P g χ) ?_
    rw [Functor.comp_map, Functor.map_preimage]
    exact IsHomLift.fac P g χ
  · rw [Functor.map_comp, Functor.map_preimage, he]
  · rw [Functor.map_preimage]
    exact huniq _ ⟨isHomLift_map_of_comp (toCategory C) P g χ',
      ((toCategory C).map_comp _ _).symm.trans (congrArg (toCategory C).map h₂)⟩

/-- The arrow of the category of a cocartesian arrow of the homotopy category is cocartesian. -/
theorem isStronglyCocartesian_map_toCategory {P : C ⥤ FinPtd.{u}} {R S : FinPtd.{u}} (f : R ⟶ S)
    {a b : ((truncation 2).obj (nerve C)).HomotopyCategory} (φ : a ⟶ b)
    (h : (toCategory C ⋙ P).IsStronglyCocartesian f φ) :
    P.IsStronglyCocartesian f ((toCategory C).map φ) := by
  refine { toIsHomLift := isHomLift_map_of_comp (toCategory C) P f φ,
           universal_property' := fun {c} g φ' hφ' => ?_ }
  let c' := (ofCategory C).obj c
  let φ₀ : a ⟶ c' := (toCategory C).preimage (show (toCategory C).obj a ⟶ (toCategory C).obj c' from φ')
  have hl : (toCategory C ⋙ P).IsHomLift (f ≫ (show S ⟶ P.obj ((toCategory C).obj c') from g)) φ₀ := by
    refine IsHomLift.of_fac _ _ _ (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ (f ≫ g) φ' hφ')
      (@IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ (f ≫ g) φ' hφ') ?_
    rw [Functor.comp_map, Functor.map_preimage]
    exact @IsHomLift.fac _ _ _ _ P _ _ _ _ (f ≫ g) φ' hφ'
  obtain ⟨χ, ⟨hχ, he⟩, huniq⟩ :=
    @Functor.IsStronglyCocartesian.universal_property _ _ _ _ (toCategory C ⋙ P) _ _ _ _ f _ h _ c'
      g _ rfl φ₀ hl
  refine ⟨(toCategory C).map χ, ⟨isHomLift_map_of_comp (toCategory C) P g χ, ?_⟩,
    fun χ' ⟨h₁, h₂⟩ => ?_⟩
  · exact ((toCategory C).map_comp φ χ).symm.trans
      ((congrArg (toCategory C).map he).trans (Functor.map_preimage _ _))
  · let χ₀ : b ⟶ c' := (toCategory C).preimage
      (show (toCategory C).obj b ⟶ (toCategory C).obj c' from χ')
    have hχ₀ : χ₀ = χ := by
      refine huniq χ₀ ⟨?_, (toCategory C).map_injective ?_⟩
      · refine IsHomLift.of_fac _ _ _ (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ g χ' h₁)
          (@IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ g χ' h₁) ?_
        rw [Functor.comp_map, Functor.map_preimage]
        exact @IsHomLift.fac _ _ _ _ P _ _ _ _ g χ' h₁
      · rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
        exact h₂
    exact ((Functor.map_preimage (toCategory C) _).symm.trans (congrArg (toCategory C).map hχ₀))

end Nerves

section Monoid

variable (A : Type u) [AddCommMonoid A]

/-- Finite families of elements of `A`. -/
structure Weights : Type u where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  val : Fin card → A

variable {A}

/-- The sum of the members over a point of the target. -/
def fibreSum {m k : ℕ} (φ : Fin m → Option (Fin k)) (g : Fin m → A) (j : Fin k) : A :=
  ∑ i, if φ i = some j then g i else 0

theorem fibreSum_comp {m k l : ℕ} (φ : Fin m → Option (Fin k)) (ψ : Fin k → Option (Fin l))
    (g : Fin m → A) (c : Fin l) :
    fibreSum ψ (fibreSum φ g) c = fibreSum (fun i => (φ i).bind ψ) g c := by
  unfold fibreSum
  rw [Finset.sum_congr rfl fun j _ => (show (if ψ j = some c then
    ∑ i, if φ i = some j then g i else 0 else 0) =
      ∑ i, if φ i = some j ∧ ψ j = some c then g i else 0 by
    by_cases h : ψ j = some c <;> simp [h])]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h : φ i with _ | a
  · simp [h]
  · simp [h, ite_and, Finset.sum_ite_eq]

instance : Category.{0} (Weights A) where
  Hom X Y := { φ : Fin X.card → Option (Fin Y.card) // fibreSum φ X.val = Y.val }
  id X := ⟨some, funext fun j => by simp [fibreSum]⟩
  comp f g := ⟨fun i => (f.1 i).bind g.1, by
    refine (funext fun c => ?_).trans g.2
    rw [← fibreSum_comp, f.2]⟩
  id_comp _ := rfl
  comp_id f := Subtype.ext (funext fun _ => Option.bind_fun_some _)
  assoc _ _ _ := Subtype.ext (funext fun _ => Option.bind_assoc _ _ _)

/-- The index set. -/
def weightsIndex : Weights A ⥤ FinPtd.{u} where
  obj X := FinPtd.of X.card
  map f := f.1

theorem hom_ext' {X Y : Weights A} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

theorem isHomLift {X Y : Weights A} (f : X ⟶ Y) :
    (weightsIndex (A := A)).IsHomLift (show FinPtd.of X.card ⟶ FinPtd.of Y.card from f.1) f :=
  IsHomLift.map (weightsIndex (A := A)) f

theorem eq_index {X Y : Weights A} (f : X ⟶ Y) (g : FinPtd.of.{u} X.card ⟶ FinPtd.of Y.card)
    (h : (weightsIndex (A := A)).IsHomLift g f) : f.1 = g := by
  have : (weightsIndex (A := A)).IsHomLift (R := weightsIndex.obj X) (S := weightsIndex.obj Y) g f := h
  exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (weightsIndex (A := A)) X Y g f this).symm

theorem isCocart {X Y : Weights A} (f : X ⟶ Y) :
    (weightsIndex (A := A)).IsStronglyCocartesian
      (show FinPtd.of X.card ⟶ FinPtd.of Y.card from f.1) f := by
  refine { toIsHomLift := isHomLift f, universal_property' := fun {Z} g φ hφ => ?_ }
  have h : φ.1 = fun i => (f.1 i).bind g := eq_index φ _ hφ
  refine ⟨⟨g, ?_⟩, ⟨IsHomLift.map (weightsIndex (A := A)) ⟨g, _⟩, hom_ext' h.symm⟩, ?_⟩
  · rw [← f.2, ← φ.2, h]
    exact funext fun c => fibreSum_comp _ _ _ c
  · rintro χ ⟨hχ, -⟩
    exact hom_ext' (eq_index χ _ hχ)

/-- The family with one member. -/
def one (x : A) : Weights A := ⟨1, ![x]⟩

/-- The family of two members. -/
def two (x y : A) : Weights A := ⟨2, ![x, y]⟩

/-- The morphism to a member. -/
def member {n : ℕ} (g : Fin n → A) (i : Fin n) : (⟨n, g⟩ : Weights A) ⟶ one (g i) :=
  ⟨FinPtd.rho.{u} n i, funext fun (j : Fin 1) => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [fibreSum, FinPtd.rho, one]⟩

theorem isOperatorTuple_two (x y : A) (π : ∀ i : Fin 2, two x y ⟶ ![one x, one y] i)
    (h : π = Fin.cons (α := fun i : Fin 2 => two x y ⟶ ![one x, one y] i) (member ![x, y] 0)
      (Fin.cons (member ![x, y] 1) (fun i => i.elim0))) :
    IsOperatorTuple (weightsIndex (A := A)) π := by
  subst h
  intro i
  fin_cases i
  · exact isCocart (member ![x, y] 0)
  · exact isCocart (member ![x, y] 1)

theorem isDualPair_of_add_eq_zero {x y : A} (h : x + y = 0) :
    IsDualPair (weightsIndex (A := A)) (one x) (one y) := by
  let π : ∀ (a b : A) (i : Fin 2), two a b ⟶ ![one a, one b] i := fun a b =>
    Fin.cons (α := fun i : Fin 2 => two a b ⟶ ![one a, one b] i) (member ![a, b] 0)
      (Fin.cons (member ![a, b] 1) (fun i => i.elim0))
  have hπ : ∀ a b, IsOperatorTuple (weightsIndex (A := A)) (π a b) := fun a b =>
    isOperatorTuple_two a b _ rfl
  let z : Weights A := ⟨0, ![]⟩
  let toUnitA : z ⟶ one 0 := ⟨FinPtd.fold.{u} 0, funext fun (j : Fin 1) => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [fibreSum, one, z]⟩
  let mul : ∀ a b : A, a + b = 0 → (two a b ⟶ one 0) := fun a b hab => ⟨FinPtd.fold.{u} 2,
    funext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp [fibreSum, FinPtd.fold, one, two]; exact (Fin.sum_univ_two _).trans hab⟩
  let swap : ∀ a b : A, two a b ⟶ two b a := fun a b => ⟨![some (1 : Fin 2), some (0 : Fin 2)],
    funext fun (j : Fin 2) => by fin_cases j <;> refine (Fin.sum_univ_two _).trans ?_ <;> simp [two]⟩
  have zig : ∀ (a b : A) (hab : a + b = 0) (hba : b + a = 0),
      IsZigzag (weightsIndex (A := A)) toUnitA (π a b) (π b a) (mul a b hab) toUnitA
        (mul b a hba) := by
    intro a b hab hba
    let w : Weights A := ⟨3, ![a, b, a]⟩
    let e : w ⟶ two a b := ⟨![some (0 : Fin 2), some (1 : Fin 2), none], funext fun (j : Fin 2) => by
      fin_cases j <;> simp [fibreSum, w, two, Fin.sum_univ_three]⟩
    let e' : w ⟶ two b a := ⟨![none, some (0 : Fin 2), some (1 : Fin 2)], funext fun (j : Fin 2) => by
      fin_cases j <;> simp [fibreSum, w, two, Fin.sum_univ_three]⟩
    let am : w ⟶ two 0 a := ⟨![some (0 : Fin 2), some (0 : Fin 2), some (1 : Fin 2)], funext fun (j : Fin 2) => by
      fin_cases j <;> simp [fibreSum, w, two, Fin.sum_univ_three, hab]⟩
    let bm : w ⟶ two a 0 := ⟨![some (0 : Fin 2), some (1 : Fin 2), some (1 : Fin 2)], funext fun (j : Fin 2) => by
      fin_cases j <;> simp [fibreSum, w, two, Fin.sum_univ_three, hba]⟩
    let o : one a ⟶ z := ⟨fun _ => none, funext fun j => j.elim0⟩
    let ι : one a ⟶ two a 0 := ⟨![some (0 : Fin 2)], funext fun (j : Fin 2) => by
      fin_cases j <;> refine (Fin.sum_univ_one _).trans ?_ <;> simp [one, two]⟩
    let jm : one a ⟶ two 0 a := ⟨![some (1 : Fin 2)], funext fun (j : Fin 2) => by
      fin_cases j <;> refine (Fin.sum_univ_one _).trans ?_ <;> simp [one, two]⟩
    let r : two a 0 ⟶ one a := ⟨FinPtd.fold.{u} 2, funext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp [fibreSum, FinPtd.fold, one, two]; exact (Fin.sum_univ_two _).trans (by simp)⟩
    let k : two 0 a ⟶ one a := ⟨FinPtd.fold.{u} 2, funext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp [fibreSum, FinPtd.fold, one, two]; exact (Fin.sum_univ_two _).trans (by simp)⟩
    refine ⟨w, two 0 a, two a 0,
      Fin.cons (α := fun i : Fin 3 => w ⟶ ![one a, one b, one a] i) (member ![a, b, a] 0)
        (Fin.cons (member ![a, b, a] 1) (Fin.cons (member ![a, b, a] 2) fun i => i.elim0)),
      π 0 a, π a 0, e, e', am, bm, o, ι, jm, r, k,
      ⟨fun i => ?_, hπ _ _, hπ _ _⟩, ⟨isHomLift e, ?_, ?_⟩, ⟨isHomLift e', ?_, ?_⟩,
      ⟨isHomLift am, ?_, ?_⟩, ⟨isHomLift bm, ?_, ?_⟩, isHomLift o, ⟨isHomLift ι, ?_, ?_⟩,
      ⟨isHomLift jm, ?_, ?_⟩, ⟨isHomLift r, ?_⟩, ⟨isHomLift k, ?_, ?_⟩⟩
    case refine_1 =>
      fin_cases i
      exacts [isCocart (member ![a, b, a] 0), isCocart (member ![a, b, a] 1),
        isCocart (member ![a, b, a] 2)]
    all_goals exact hom_ext' (funext fun i => by fin_cases i <;> rfl)
  refine ⟨rfl, rfl, z, one 0, two y x, toUnitA, π y x, mul y x (by rw [add_comm]; exact h),
    one 0, two x y, π x y, mul x y h, toUnitA, swap x y, swap y x,
    ⟨hπ _ _, hπ _ _⟩, isCocart toUnitA, isCocart (mul x y h), isHomLift toUnitA, isHomLift (mul y x ((add_comm y x).trans h)),
    ⟨isHomLift (swap x y), ?_, ?_⟩, ⟨isHomLift (swap y x), ?_, ?_⟩, zig x y h ((add_comm y x).trans h), ?_⟩
  case refine_5 =>
    have e₁ : swap y x ≫ mul x y h = mul y x (by rw [add_comm]; exact h) :=
      hom_ext' (funext fun i => by fin_cases i <;> rfl)
    have e₂ : swap x y ≫ mul y x (by rw [add_comm]; exact h) = mul x y h :=
      hom_ext' (funext fun i => by fin_cases i <;> rfl)
    rw [e₁, e₂]
    exact zig y x ((add_comm y x).trans h) h
  all_goals exact hom_ext' (funext fun i => by fin_cases i <;> rfl)

/-- An element of an abelian group is dual to its negative. -/
theorem isDualPair_neg {A : Type u} [AddCommGroup A] (x : A) :
    IsDualPair (weightsIndex (A := A)) (one x) (one (-x)) :=
  isDualPair_of_add_eq_zero (add_neg_cancel x)

/-- The tensor product of dual objects is the unit. -/
theorem add_eq_zero_of_isDualPair {x y : A}
    (h : IsDualPair (weightsIndex (A := A)) (one x) (one y)) : x + y = 0 := by
  obtain ⟨-, -, ⟨zc, zv⟩, u, q, h0, κ, ε, ⟨tc, tv⟩, ⟨pc, pv⟩, π, c, η, s, s', ⟨hπ, -⟩, -, hc,
    hη, -⟩ := h
  have hc' := hc.toIsHomLift
  have hπ₀ := (hπ 0).toIsHomLift
  have hπ₁ := (hπ 1).toIsHomLift
  have hz : zc = 0 := congrArg ULift.down (@IsHomLift.domain_eq _ _ _ _
    (weightsIndex (A := A)) _ _ _ _ _ η hη)
  have ht : tc = 1 := congrArg ULift.down (@IsHomLift.codomain_eq _ _ _ _
    (weightsIndex (A := A)) _ _ _ _ _ η hη)
  have hp : pc = 2 := congrArg ULift.down (@IsHomLift.domain_eq _ _ _ _
    (weightsIndex (A := A)) _ _ _ _ _ c hc')
  subst hz ht hp
  have e₁ := congrFun η.2 (0 : Fin 1)
  have e₂ := congrFun c.2 (0 : Fin 1)
  have e₃ := congrFun (π 0).2 (0 : Fin 1)
  have e₄ := congrFun (π 1).2 (0 : Fin 1)
  rw [eq_index η _ hη] at e₁
  rw [eq_index c _ hc'] at e₂
  rw [eq_index (Y := one x) (π 0) _ hπ₀] at e₃
  rw [eq_index (Y := one y) (π 1) _ hπ₁] at e₄
  simp [fibreSum, FinPtd.rho, FinPtd.fold, one, Fin.sum_univ_two] at e₁ e₂ e₃ e₄
  rw [← e₃, ← e₄, e₂, ← e₁]

/-- In the natural numbers only `0` has a dual. -/
theorem not_isDualPair_one (y : ℕ) : ¬ IsDualPair (weightsIndex (A := ℕ)) (one 1) (one y) :=
  fun h => by simpa using add_eq_zero_of_isDualPair h

/-- In the integers `3` is dual to `-3` and to nothing else. -/
theorem isDualPair_three_iff (y : ℤ) :
    IsDualPair (weightsIndex (A := ℤ)) (one 3) (one y) ↔ y = -3 :=
  ⟨fun h => by have := add_eq_zero_of_isDualPair h; omega, fun h => h ▸ isDualPair_neg 3⟩

/-- There is a category of operators with a dual pair. -/
theorem exists_isDualPair : ∃ (E : Type) (_ : Category.{0} E) (P : E ⥤ FinPtd.{0}) (x y : E),
    IsDualPair P x y :=
  ⟨Weights ℤ, inferInstance, weightsIndex, one 3, one (-3), isDualPair_neg 3⟩

/-- The family with one member lies over `{*, 1}`. -/
theorem one_mem (x : A) :
    nerveEquiv.symm (one x) ∈
      (underlying (nerveMap (weightsIndex (A := A)))).obj (Opposite.op ⦋0⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ComposableArrows.ext₀ rfl⟩

/-- The dualisable objects of an abelian monoid are the elements with an inverse. -/
theorem isDualisable_iff (x : A) :
    IsDualisable (nerveMap (weightsIndex (A := A)))
        ⟨nerveEquiv.symm (one x), one_mem x⟩ ↔ ∃ y, x + y = 0 := by
  constructor
  · rintro ⟨⟨y, hy⟩, h⟩
    obtain ⟨⟨c, g⟩, rfl⟩ := nerveEquiv.symm.surjective (α := Weights A) y
    rw [← toCategory_comp] at h
    have hP := Operators.isDualPair_map (P' := weightsIndex (A := A)) (toCategory (Weights A))
      (fun f a b φ hφ => by
        have h' := isHomLift_map_of_comp (toCategory (Weights A)) weightsIndex f φ
        subst_hom_lift (weightsIndex (A := A)) f ((toCategory (Weights A)).map φ)
        exact isCocart _) h
    obtain rfl : c = 1 := congrArg ULift.down hP.2.1
    have hg : (⟨1, g⟩ : Weights A) = one (g 0) :=
      congrArg (Weights.mk 1) (funext fun j : Fin 1 => by fin_cases j; rfl)
    exact ⟨g 0, add_eq_zero_of_isDualPair (hg ▸ hP)⟩
  · rintro ⟨y, hxy⟩
    refine ⟨⟨nerveEquiv.symm (one y), one_mem y⟩, ?_⟩
    refine Operators.isDualPair_map (P' := homotopyIndex (nerveMap (weightsIndex (A := A))))
      (ofCategory (Weights A)) (fun {R S} f {a b} φ hφ => ?_) ?_
    · have h' := isHomLift_map_of_comp (ofCategory (Weights A))
        (homotopyIndex (nerveMap (weightsIndex (A := A)))) f φ
      rw [show homotopyIndex (nerveMap (weightsIndex (A := A))) =
        toCategory (Weights A) ⋙ weightsIndex from (toCategory_comp (Weights A)).symm] at h' ⊢
      refine isStronglyCocartesian_of_toCategory (Weights A) f _ h' ?_
      have hl := isHomLift_map_of_comp (toCategory (Weights A)) weightsIndex f
        ((ofCategory (Weights A)).map φ)
      subst_hom_lift (weightsIndex (A := A)) f
        ((toCategory (Weights A)).map ((ofCategory (Weights A)).map φ))
      exact isCocart _
    · rw [show ofCategory (Weights A) ⋙ homotopyIndex (nerveMap (weightsIndex (A := A))) =
        weightsIndex by rw [← toCategory_comp, ← Functor.assoc, ofCategory_toCategory]; rfl]
      exact isDualPair_of_add_eq_zero hxy

/-- Example and non-example: `3` is dualisable among the integers and not among the naturals. -/
theorem isDualisable_three_int_not_nat :
    IsDualisable (nerveMap (weightsIndex (A := ℤ))) ⟨nerveEquiv.symm (one 3), one_mem 3⟩ ∧
      ¬ IsDualisable (nerveMap (weightsIndex (A := ℕ)))
        ⟨nerveEquiv.symm (one 3), one_mem 3⟩ :=
  ⟨(isDualisable_iff 3).2 ⟨-3, by simp⟩, fun h => by
    obtain ⟨y, hy⟩ := (isDualisable_iff (3 : ℕ)).1 h
    omega⟩

/-- Every symmetric monoidal infinity-category has a dualisable object, its unit. -/
theorem exists_isDualisable (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ x, IsDualisable C.proj x := by
  let hP := Operators.isOperatorCategory_homotopyIndex C
  let e : Operators.Colours hP := MonoidalCategoryStruct.tensorUnit _
  obtain ⟨v, hv⟩ := Operators.exists_fibreObj_eq C e.1 e.2
  refine ⟨v, v, ?_⟩
  rw [show Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) v.1 = e.1 from hv]
  exact Operators.isDualPair_of_exactPairing hP e e

end Monoid

/-- In a symmetric monoidal infinity-category an object is dualisable exactly when it has a dual in
the symmetric monoidal category that its homotopy category forms. -/
theorem isDualisable_iff_exactPairing_homotopyCategory (C : SymmetricMonoidalInfinityCategory.{u})
    (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    IsDualisable C.proj x ↔
      ∃ y : Operators.Colours (Operators.isOperatorCategory_homotopyIndex C),
        Nonempty (ExactPairing
          ((Operators.underlyingToColours C).obj (Truncated.HomotopyCategory.mk x)) y) :=
  Operators.isDualisable_iff_exactPairing

section ZeroMorphisms

open Operators

/-- An evaluation and a coevaluation do not make a dual: with zero morphisms between any two
natural numbers `1` has both, the triangle composite is zero, and `1` has no dual. -/
theorem not_isDualPair_zeroNat (y : ZeroNat) :
    ¬ IsDualPair ZeroNat.index ⟨1, fun _ => 1⟩ y := by
  intro hdual
  obtain ⟨-, -, z, u, q, h, κ, ε, t, p, π, c, η, s, s', ⟨hπ, -⟩, -, hc, hη, -, -, -,
    ⟨w, tx, xu, ω, τ, σ, e, e', a, b, o, ι, j, r, k, ⟨-, hτ, -⟩, -, -, -, -, -, -,
      ⟨-, hjτ, -⟩, -, ⟨hk, -, hjk⟩⟩, -⟩ := hdual
  obtain ⟨zc, zv⟩ := z
  obtain ⟨tc, tv⟩ := t
  obtain ⟨pc, pv⟩ := p
  obtain ⟨xc, xv⟩ := tx
  obtain rfl : zc = 0 := congrArg ULift.down
    (@IsHomLift.domain_eq _ _ _ _ ZeroNat.index _ _ _ _ _ η hη)
  obtain rfl : tc = 1 := congrArg ULift.down
    (@IsHomLift.codomain_eq _ _ _ _ ZeroNat.index _ _ _ _ _ η hη)
  obtain rfl : pc = 2 := congrArg ULift.down
    (@IsHomLift.domain_eq _ _ _ _ ZeroNat.index _ _ _ _ _ c hc.toIsHomLift)
  obtain rfl : xc = 2 := congrArg ULift.down
    (@IsHomLift.domain_eq _ _ _ _ ZeroNat.index _ _ _ _ _ k hk)
  have hjk' : (j ≫ k).nonzero 0 := by rw [hjk]; trivial
  have hj : ∀ i, j.nonzero i := fun i => hjk'.2 i (congrFun (ZeroNat.index_eq k _ hk) i)
  have hη₀ : η.nonzero 0 := by
    have := hτ 0
    have hj₀ : (j ≫ τ 0).nonzero (0 : Fin 1) :=
      ⟨ZeroNat.nonzero_of_isStronglyCocartesian (FinPtd.rho 2 0) (τ 0) _, fun i _ => hj i⟩
    rw [hjτ] at hj₀
    exact hj₀.1
  have ht : tv 0 = 0 := (η.sum_eq 0 hη₀).symm.trans (Fintype.sum_empty _)
  have hp : ∀ i, pv i = 0 := fun i => by
    have hs := c.sum_eq 0 (ZeroNat.nonzero_of_isStronglyCocartesian (FinPtd.fold 2) c 0)
    rw [show c.index = fun _ => some 0 from ZeroNat.index_eq c _ hc.toIsHomLift] at hs
    simp only [ZeroNat.fibreSum, if_true] at hs
    rw [ht] at hs
    exact Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i)
  have := hπ 0
  have h1 := (π 0).sum_eq (0 : Fin 1)
    (ZeroNat.nonzero_of_isStronglyCocartesian (FinPtd.rho 2 0) (π 0) _)
  have h0 : (0 : ℕ) = 1 :=
    (Finset.sum_eq_zero fun i _ => by
      split
      exacts [hp i, rfl]).symm.trans h1
  exact zero_ne_one h0

/-- The tuple with the single member `1` lies over `{*, 1}`. -/
theorem oneNat_mem :
    nerveEquiv.symm (⟨1, fun _ => 1⟩ : ZeroNat) ∈
      (underlying (nerveMap ZeroNat.index)).obj (Opposite.op ⦋0⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ComposableArrows.ext₀ rfl⟩

/-- With zero morphisms between the natural numbers `1` is not dualisable, although it has an
evaluation and a coevaluation with every object. -/
theorem not_isDualisable_zeroNat :
    ¬ IsDualisable (nerveMap ZeroNat.index)
      ⟨nerveEquiv.symm (⟨1, fun _ => 1⟩ : ZeroNat), oneNat_mem⟩ := by
  rintro ⟨⟨y, hy⟩, h⟩
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective (α := ZeroNat) y
  rw [← toCategory_comp] at h
  exact not_isDualPair_zeroNat Y (Operators.isDualPair_map (P' := ZeroNat.index)
    (toCategory ZeroNat) (fun f _ _ φ hφ => isStronglyCocartesian_map_toCategory ZeroNat f φ hφ) h)

end ZeroMorphisms

section Types

/-- Types with the cartesian product. -/
def types : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨nerve TypeProd, TypeProd.proj, TypeProd.isSymmetricMonoidal_proj⟩

theorem single_mem (A : Type) :
    (nerveEquiv (C := TypeProd)).symm (TypeProd.single.obj A) ∈
      (underlying types.proj).obj (Opposite.op ⦋0⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ComposableArrows.ext₀ rfl⟩

/-- The empty type is not dualisable: the unit has no map to a product with it. -/
theorem not_isDualisable_empty : ¬ IsDualisable types.proj
    ⟨(nerveEquiv (C := TypeProd)).symm (TypeProd.single.obj Empty), single_mem Empty⟩ := by
  rintro ⟨y, -, -, z, u, q, h0, κ, ε, t, p, π, c, η, s, s', ⟨hπ, -⟩, -, hc, hη, -⟩
  obtain ⟨p', rfl⟩ := Truncated.HomotopyCategory.mk_surjective p
  obtain ⟨t', rfl⟩ := Truncated.HomotopyCategory.mk_surjective t
  obtain ⟨z', rfl⟩ := Truncated.HomotopyCategory.mk_surjective z
  obtain ⟨⟨n, X⟩, rfl⟩ := (nerveEquiv (C := TypeProd)).symm.surjective p'
  obtain ⟨⟨m, T⟩, rfl⟩ := (nerveEquiv (C := TypeProd)).symm.surjective t'
  obtain ⟨⟨l, Z⟩, rfl⟩ := (nerveEquiv (C := TypeProd)).symm.surjective z'
  have := hc.toIsHomLift
  have hn : n = 2 := congrArg ULift.down (IsHomLift.domain_eq (homotopyIndex types.proj)
    (FinPtd.fold.{1} 2) c)
  have hm : m = 1 := congrArg ULift.down (IsHomLift.codomain_eq (homotopyIndex types.proj)
    (FinPtd.fold.{1} 2) c)
  have hl : l = 0 := congrArg ULift.down (@IsHomLift.domain_eq _ _ _ _
    (homotopyIndex types.proj) _ _ _ _ _ η hη)
  subst hn hm hl
  let pr : (⟨2, X⟩ : TypeProd) ⟶ TypeProd.single.obj Empty := (toCategory TypeProd).map (π 0)
  let ψ : (⟨2, X⟩ : TypeProd) ⟶ TypeProd.single.obj Empty :=
    ⟨fun _ => some (0 : Fin 1), fun (j : Fin 1) v =>
      pr.map j fun i _ => v i (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩
  let φ' := Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm
    (show nerveEquiv (nerveEquiv.symm (⟨2, X⟩ : TypeProd)) ⟶
      nerveEquiv (nerveEquiv.symm (TypeProd.single.obj Empty)) from ψ)).toTruncated
  have hφ : (homotopyIndex types.proj).IsHomLift (FinPtd.fold.{1} 2 ≫ 𝟙 (FinPtd.of.{1} 1)) φ' := by
    rw [Category.comp_id, show homotopyIndex types.proj = toCategory TypeProd ⋙ TypeProd.index from
      (toCategory_comp TypeProd).symm]
    have e : (toCategory TypeProd).map φ' = ψ :=
      (toCategory_map_homMk TypeProd _).trans (nerve.homEquiv.apply_symm_apply _)
    have e' : ((toCategory TypeProd) ⋙ TypeProd.index).map φ' = FinPtd.fold.{1} 2 := by
      exact (congrArg TypeProd.index.map e).trans rfl
    rw [← e']
    exact IsHomLift.map _ φ'
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ :=
    @Functor.IsStronglyCocartesian.universal_property _ _ _ _ (homotopyIndex types.proj) _ _ _ _
      (FinPtd.fold.{1} 2) c hc _ _ (𝟙 (FinPtd.of.{1} 1)) _ rfl φ' hφ
  let g : (⟨1, T⟩ : TypeProd) ⟶ TypeProd.single.obj Empty := (toCategory TypeProd).map χ
  let w : (⟨0, Z⟩ : TypeProd) ⟶ ⟨1, T⟩ := (toCategory TypeProd).map η
  exact (g.map (0 : Fin 1) fun i _ => w.map i fun j => Fin.elim0 j).elim

end Types

end InfinityCat.DualisableTests
