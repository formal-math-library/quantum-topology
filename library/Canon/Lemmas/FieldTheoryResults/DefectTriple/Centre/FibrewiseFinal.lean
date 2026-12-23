/-
Final objects among maps on a fibred category from final objects on the fibres.
-/
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibrewiseExtension

/-!
# Fibrewise final sections

Let `P : J ⥤ B` be fibred and on each fibre a class of maps be given, kept by pushing along
cartesian arrows, with a final member.  Then there is a map on `J` that is this member on each
fibre, and it is final among the maps on `J` that lie in the classes on the fibres: maps on `J`
times the faces of a simplex that end in it fill.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.timeClasses`, `FieldTheoryResults.DefectTriple.timeSlice`.
* `FieldTheoryResults.DefectTriple.IsFinalDatum`, with `IsFinalDatum.exists_section` and
  `IsFinalDatum.exists_fill`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

section TimeClasses

variable {J : Type u} [Category.{0} J] {T : Type} [Category.{0} T] {κ : Type} {ι : Type w}
  (K : κ → T → Prop) (A : ι → J → Prop)

/-- On a category times `T`: the classes of times, and those of objects. -/
def timeClasses : κ ⊕ ι → J × T → Prop
  | .inl a => fun y => K a y.2
  | .inr a => fun y => A a y.1

/-- The times other than a given one. -/
def avoids {T : Type} (l i : T) : Prop :=
  i ≠ l

variable {K}

/-- The category at a time in some class. -/
def timeSlice {t : T} {a : κ} (h : K a t) :
    nerve J ⟶ (chainsInSome (timeClasses K A) : SSet.{u}) :=
  Subcomplex.lift (nerveMap ((𝟭 _).prod' ((Functor.const _).obj t)))
    (by rintro d _ ⟨x, rfl⟩; exact ⟨.inl a, fun _ => h⟩)

end TimeClasses

variable {D J B : Type u} [Category.{0} D] [Category.{0} J] [Category.{0} B] {V : SSet.{u}}

section Times

variable (P : J ⥤ B) (k : ℕ)

/-- Lifts along the projection from a product with places. -/
theorem isHomLift_fst_iff {R S : B} (f : R ⟶ S) {x y : J × Fin (k + 1)} (φ : x ⟶ y) :
    (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).IsHomLift f φ ↔ P.IsHomLift f φ.1 :=
  ⟨fun _ => IsHomLift.of_fac' P f φ.1
    (IsHomLift.domain_eq (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P) f φ :)
    (IsHomLift.codomain_eq (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P) f φ :)
    (IsHomLift.fac' (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P) f φ :),
  fun _ => IsHomLift.of_fac' _ f φ (IsHomLift.domain_eq P f φ.1 :)
    (IsHomLift.codomain_eq P f φ.1 :) (IsHomLift.fac' P f φ.1 :)⟩

/-- A product of a fibred category with places is fibred. -/
instance isFibered_fst_comp [P.IsFibered] :
    (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun a R f => by
    let φ := Functor.IsPreFibered.pullbackMap (p := P) (rfl : P.obj a.1 = _) f
    let ψ : ((Functor.IsPreFibered.pullbackObj (p := P) (rfl : P.obj a.1 = _) f, a.2) :
        J × Fin (k + 1)) ⟶ a := (φ, 𝟙 a.2)
    have : (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).IsHomLift f ψ :=
      (isHomLift_fst_iff P k f ψ).2 (inferInstanceAs (P.IsHomLift f φ))
    refine ⟨_, ψ, { universal_property' := fun {a'} g φ' h => ?_ }⟩
    have hφ : P.IsHomLift (g ≫ f) φ'.1 := (isHomLift_fst_iff P k _ φ').1 h
    obtain ⟨χ, ⟨hχ, hχf⟩, hu⟩ :=
      Functor.IsStronglyCartesian.universal_property P f φ g (g ≫ f) rfl φ'.1
    refine ⟨(χ, φ'.2), ⟨(isHomLift_fst_iff P k g _).2 hχ,
      Prod.ext hχf (Subsingleton.elim _ _)⟩, fun χ' ⟨h₁, h₂⟩ => ?_⟩
    exact Prod.ext (hu χ'.1 ⟨(isHomLift_fst_iff P k g χ').1 h₁, congrArg Prod.fst h₂⟩)
      (Subsingleton.elim _ _)

/-- Cartesian arrows keep the place. -/
theorem place_eq_of_isStronglyCartesian {R S : B} (f : R ⟶ S) {x y : J × Fin (k + 1)}
    (φ : x ⟶ y) [(CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).IsStronglyCartesian f φ] :
    x.2 = y.2 := by
  let φ' : ((x.1, y.2) : J × Fin (k + 1)) ⟶ y := (φ.1, 𝟙 y.2)
  have : (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).IsHomLift f φ' :=
    (isHomLift_fst_iff P k f φ').2 ((isHomLift_fst_iff P k f φ).1 inferInstance)
  obtain ⟨χ, -, -⟩ := Functor.IsStronglyCartesian.universal_property
    (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P) f φ (𝟙 R) f (Category.id_comp f).symm φ'
  exact le_antisymm (leOfHom φ.2) (leOfHom χ.2)

/-- The first component of a cartesian arrow is cartesian. -/
theorem isStronglyCartesian_fst {R S : B} (f : R ⟶ S) {x y : J × Fin (k + 1)} (φ : x ⟶ y)
    [(CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).IsStronglyCartesian f φ] :
    P.IsStronglyCartesian f φ.1 := by
  have : P.IsHomLift f φ.1 := (isHomLift_fst_iff P k f φ).1 inferInstance
  refine { universal_property' := fun {a} g φ' h => ?_ }
  let ψ : ((a, x.2) : J × Fin (k + 1)) ⟶ y := (φ', φ.2)
  have : (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).IsHomLift (g ≫ f) ψ :=
    (isHomLift_fst_iff P k _ ψ).2 h
  obtain ⟨χ, ⟨hχ, hχf⟩, hu⟩ := Functor.IsStronglyCartesian.universal_property
    (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P) f φ g (g ≫ f) rfl ψ
  refine ⟨χ.1, ⟨(isHomLift_fst_iff P k g χ).1 hχ, congrArg Prod.fst hχf⟩, fun χ' ⟨h₁, h₂⟩ => ?_⟩
  let χ'' : ((a, x.2) : J × Fin (k + 1)) ⟶ x := (χ', 𝟙 x.2)
  exact congrArg Prod.fst (hu χ''
    ⟨(isHomLift_fst_iff P k g χ'').2 h₁, Prod.ext h₂ (Subsingleton.elim _ _)⟩)

/-- A fibre of the product is the fibre times the places. -/
def toFiberProd (S : B) :
    (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).Fiber S ⥤ P.Fiber S × Fin (k + 1) where
  obj y := (⟨y.1.1, y.2⟩, y.1.2)
  map f := (⟨f.1.1, (isHomLift_fst_iff P k _ f.1).1 f.2⟩, f.1.2)

/-- The fibre times the places is a fibre of the product. -/
def ofFiberProd (S : B) :
    P.Fiber S × Fin (k + 1) ⥤ (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).Fiber S where
  obj y := ⟨(y.1.1, y.2), y.1.2⟩
  map f := ⟨(f.1.1, f.2), (isHomLift_fst_iff P k _ _).2 f.1.2⟩

/-- The fibre at a place. -/
abbrev timeIncl (S : B) (i : Fin (k + 1)) :
    P.Fiber S ⥤ (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).Fiber S :=
  (𝟭 _).prod' ((Functor.const _).obj i) ⋙ ofFiberProd P k S

/-- Functors to a fibre of the product are determined by the objects and the places. -/
theorem fiberProd_functor_ext {S : B} {E : Type*} [Category E]
    {F G : E ⥤ (CategoryTheory.Prod.fst J (Fin (k + 1)) ⋙ P).Fiber S}
    (h₁ : F ⋙ toFiberProd P k S ⋙ CategoryTheory.Prod.fst _ _ =
      G ⋙ toFiberProd P k S ⋙ CategoryTheory.Prod.fst _ _)
    (h₂ : ∀ e, (F.obj e).1.2 = (G.obj e).1.2) : F = G :=
  congrArg₂ (fun F₁ F₂ => Functor.prod' F₁ F₂ ⋙ ofFiberProd P k S) h₁
    (CategoryTheory.Functor.ext h₂ fun _ _ _ => Subsingleton.elim _ _ :
      F ⋙ toFiberProd P k S ⋙ CategoryTheory.Prod.snd _ _ =
        G ⋙ toFiberProd P k S ⋙ CategoryTheory.Prod.snd _ _)

end Times

variable (q : V ⟶ nerve D) (P : J ⥤ B) (τ : J ⥤ D) {ι : Type w} (A : ι → J → Prop)

/-- The classes on a fibre. -/
abbrev fibreClasses (S : B) : ι → P.Fiber S → Prop :=
  fun a y => A a y.1

/-- A class `C` of maps on each fibre, kept by pushing along cartesian arrows, with a member `t S`
that is final among the maps with the values `fA` on the chains in some `A`: maps on the fibre
times a category with slices in `C` fill, if they end in `t S` outside the given classes. -/
structure IsFinalDatum (fA : (chainsInSome A : SSet.{u}) ⟶ V)
    (C : ∀ S, (nerve (P.Fiber S) ⟶ V) → Prop) (t : ∀ S, nerve (P.Fiber S) ⟶ V) : Prop where
  /-- `fA` lies over `τ`. -/
  fA_comp : fA ≫ q = (chainsInSome A).ι ≫ nerveMap τ
  /-- `A` is stable under cartesian arrows. -/
  mem_of_cartesian : ∀ a {x x' : J} (φ : x ⟶ x') {R S : B} (f : R ⟶ S)
    [P.IsStronglyCartesian f φ], A a x' → A a x
  /-- `fA` sends cartesian arrows to coCartesian ones. -/
  isCoCartesianEdge : ∀ a {x x' : J} (φ : x ⟶ x') {R S : B} (f : R ⟶ S)
    [P.IsStronglyCartesian f φ] (hx : A a x) (hx' : A a x'),
    IsCoCartesianEdge q (fA.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ φ, a, fun i => by
      fin_cases i
      exacts [hx, hx']⟩)
  /-- The members lie over `τ`. -/
  t_comp : ∀ S, t S ≫ q = nerveMap (Functor.Fiber.fiberInclusion ⋙ τ)
  /-- They are `fA` on the chains in `A`. -/
  t_eq : ∀ S d (x : (nerve (P.Fiber S)).obj d)
    (hx : (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ (chainsInSome A).obj d),
    fA.app d ⟨_, hx⟩ = (t S).app d x
  /-- They lie in the classes. -/
  t_mem : ∀ S, C S (t S)
  /-- Pushing along cartesian arrows keeps the classes. -/
  push : ∀ {S S' : B} (c : P.Fiber S ⥤ P.Fiber S') (g : S' ⟶ S)
    (ω : c ⋙ Functor.Fiber.fiberInclusion ⟶ Functor.Fiber.fiberInclusion),
    (∀ y, P.IsStronglyCartesian g (ω.app y)) →
    ∀ G : nerve (P.Fiber S') ⟶ V, G ≫ q = nerveMap (Functor.Fiber.fiberInclusion ⋙ τ) → C S' G →
    ∀ L : nerve (P.Fiber S) ⊗ Δ[1] ⟶ V, L ≫ q = nerveHomotopy ω ≫ nerveMap τ →
      ι₀ ≫ L = nerveMap c ≫ G →
      (∀ y : (nerve (P.Fiber S)) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ L))) →
      C S (ι₁ ≫ L)
  /-- Maps with slices in `C` that end in `t S` fill. -/
  final : ∀ (S : B) {T : Type} [Category.{0} T] {κ : Type} (K : κ → T → Prop)
    (G : (chainsInSome (timeClasses K (fibreClasses P A S)) : SSet.{u}) ⟶ V),
    G ≫ q = (chainsInSome _).ι ≫
      nerveMap (CategoryTheory.Prod.fst _ _ ⋙ Functor.Fiber.fiberInclusion ⋙ τ) →
    (∀ d (x : (nerve (P.Fiber S × T)).obj d) (a : ι)
      (h : ∀ i, A a ((x : ComposableArrows _ d.unop.len).obj i).1.1),
      G.app d ⟨x, .inr a, h⟩ = fA.app d ⟨(nerveMap (CategoryTheory.Prod.fst _ _ ⋙
        Functor.Fiber.fiberInclusion)).app d x, a, h⟩) →
    (∀ s, ∃ a, K a s) →
    (∀ {s a} (h : K a s), C S (timeSlice (fibreClasses P A S) h ≫ G)) →
    (∀ {n : ℕ} (x : ComposableArrows T n), (∀ a, ∃ i, ¬ K a (x.obj i)) →
      ∀ {a} (h : K a (x.obj (Fin.last n))), timeSlice (fibreClasses P A S) h ≫ G = t S) →
    ∃ G' : nerve (P.Fiber S × T) ⟶ V, (chainsInSome _).ι ≫ G' = G ∧
      G' ≫ q = nerveMap (CategoryTheory.Prod.fst _ _ ⋙ Functor.Fiber.fiberInclusion ⋙ τ)

variable {q P τ A} [P.IsFibered] {fA : (chainsInSome A : SSet.{u}) ⟶ V}
  {C : ∀ S, (nerve (P.Fiber S) ⟶ V) → Prop} {t : ∀ S, nerve (P.Fiber S) ⟶ V}

/-- A chain in places that misses none ends in the last. -/
theorem eq_last_of_forall_exists {k n : ℕ} (x : ComposableArrows (Fin (k + 1)) n)
    (h : ∀ l, ∃ i, ¬ x.obj i ≠ l) : x.obj (Fin.last n) = Fin.last k := by
  obtain ⟨i, hi⟩ := h (Fin.last k)
  refine le_antisymm (Fin.le_last _) ?_
  rw [← not_not.1 hi]
  exact leOfHom (x.map (homOfLE (Fin.le_last i)))

/-- **The section.**  There is a map on `J` that is `t S` on each fibre. -/
theorem IsFinalDatum.exists_section (hq : IsCoCartesianFibration q)
    (hd : IsFinalDatum q P τ A fA C t) :
    ∃ G : nerve J ⟶ V, G ≫ q = nerveMap τ ∧ (chainsInSome A).ι ≫ G = fA ∧
      ∀ S, nerveMap Functor.Fiber.fiberInclusion ≫ G = t S := by
  refine exists_fibrewise_extension hq (R := Set.univ) (Q := C)
    { fA_comp := hd.fA_comp
      F_comp := hd.t_comp
      F_eq := hd.t_eq
      mem_of_cartesian := hd.mem_of_cartesian
      isCoCartesianEdge := fun a _ => hd.isCoCartesianEdge a
      push := fun c g ω hω L hL hL₀ hLc =>
        hd.push c g ω hω _ (hd.t_comp _) (hd.t_mem _) L hL hL₀ hLc
      fill := fun S k G hG hlast hQ hA => ?_ }
  have hle : chainsInSome (timeClasses (avoids (T := Fin (k + 2))) (fibreClasses P A S)) ≤
      chainsInSome (fillClasses P A S (k + 1)) := by
    rintro d x ⟨l | a, hx⟩
    exacts [⟨.inl l, hx⟩, ⟨.inr a, hx⟩]
  have hge : chainsInSome (fillClasses P A S (k + 1)) ≤
      chainsInSome (timeClasses (avoids (T := Fin (k + 2))) (fibreClasses P A S)) := by
    rintro d x ⟨l | a, hx⟩
    exacts [⟨.inl l, hx⟩, ⟨.inr a, hx⟩]
  obtain ⟨G', hG', hG'q⟩ := hd.final S _ (Subcomplex.homOfLE hle ≫ G)
    (by rw [Category.assoc, hG]; rfl) (fun d x a h => hA d x a trivial h)
    (fun i => (exists_ne i).imp fun _ h => h.symm)
    (fun {s a} h => hQ s)
    (fun {n} x hx {a} h => Eq.trans (by rw [← eq_last_of_forall_exists x hx]; rfl) hlast)
  exact ⟨G', by rw [← Subcomplex.homOfLE_ι hge, Category.assoc, hG']; rfl, hG'q⟩

/-- **Finality of the section.**  Maps on `J` times the faces of a simplex that are `fA` on `A`,
lie in the classes on the fibres and end in the members `t S` fill. -/
theorem IsFinalDatum.exists_fill (hq : IsCoCartesianFibration q)
    (hd : IsFinalDatum q P τ A fA C t) {k : ℕ}
    (G : (chainsInSome (timeClasses (avoids (T := Fin (k + 2))) A) : SSet.{u}) ⟶ V)
    (hGq : G ≫ q = (chainsInSome _).ι ≫ nerveMap (CategoryTheory.Prod.fst _ _ ⋙ τ))
    (hA : ∀ d (x : (nerve (J × Fin (k + 2))).obj d) (a : ι)
      (h : ∀ i, A a ((x : ComposableArrows _ d.unop.len).obj i).1),
      G.app d ⟨x, .inr a, h⟩ = fA.app d ⟨(nerveMap (CategoryTheory.Prod.fst _ _)).app d x, a, h⟩)
    (hmem : ∀ {i l : Fin (k + 2)} (h : avoids l i) S,
      C S (nerveMap Functor.Fiber.fiberInclusion ≫ timeSlice A h ≫ G))
    (hlast : ∀ {l : Fin (k + 2)} (h : avoids l (Fin.last _)) S,
      nerveMap Functor.Fiber.fiberInclusion ≫ timeSlice A h ≫ G = t S) :
    ∃ G' : nerve (J × Fin (k + 2)) ⟶ V, (chainsInSome _).ι ≫ G' = G ∧
      G' ≫ q = nerveMap (CategoryTheory.Prod.fst _ _ ⋙ τ) := by
  let K : Fin (k + 2) → Fin (k + 2) → Prop := avoids
  let P' := CategoryTheory.Prod.fst J (Fin (k + 2)) ⋙ P
  -- the maps on the fibres
  have hfib : ∀ S, ∃ E : nerve (P.Fiber S × Fin (k + 2)) ⟶ V,
      E ≫ q = nerveMap (CategoryTheory.Prod.fst _ _ ⋙ Functor.Fiber.fiberInclusion ⋙ τ) ∧
      ∀ d (x : (nerve (P.Fiber S × Fin (k + 2))).obj d)
        (hx : (nerveMap (Functor.Fiber.fiberInclusion.prod (𝟭 _))).app d x ∈
          (chainsInSome (timeClasses K A)).obj d), E.app d x = G.app d ⟨_, hx⟩ := fun S => by
    let f : (chainsInSome (timeClasses K (fibreClasses P A S)) : SSet.{u}) ⟶
        (chainsInSome (timeClasses K A) : SSet.{u}) :=
      Subcomplex.lift ((chainsInSome _).ι ≫
        nerveMap ((Functor.Fiber.fiberInclusion : P.Fiber S ⥤ J).prod (𝟭 (Fin (k + 2))))) (by
        rintro d _ ⟨⟨x, l | a, hx⟩, rfl⟩
        exacts [⟨.inl l, hx⟩, ⟨.inr a, hx⟩])
    obtain ⟨E, hE, hEq⟩ := hd.final S K (f ≫ G)
      (by rw [Category.assoc, hGq]; rfl)
      (fun d x a h => hA d ((nerveMap (Functor.Fiber.fiberInclusion.prod (𝟭 _))).app d x) a h)
      (fun i => (exists_ne i).imp fun _ h => h.symm)
      (fun {s a} h => hmem h S)
      (fun {n} x hx {a} h => by
        have h' : avoids a (Fin.last _) := eq_last_of_forall_exists x hx ▸ h
        refine Eq.trans ?_ (hlast h' S)
        ext d y
        refine congrArg (G.app d) (Subtype.ext ?_)
        exact congrArg (fun i => ((y : ComposableArrows _ d.unop.len) ⋙
          Functor.Fiber.fiberInclusion).prod' ((Functor.const _).obj i))
          (eq_last_of_forall_exists x hx))
    refine ⟨E, hEq, fun d x hx => ?_⟩
    have hx' : x ∈ (chainsInSome (timeClasses K (fibreClasses P A S))).obj d := by
      obtain ⟨l | a, hl⟩ := hx
      exacts [⟨.inl l, hl⟩, ⟨.inr a, hl⟩]
    exact congrArg (fun φ => φ.app d ⟨x, hx'⟩) hE
  choose E hEq hE using hfib
  have hEC : ∀ S i, C S (nerveMap (timeIncl P (k + 1) S i) ≫ nerveMap (toFiberProd P (k + 1) S) ≫
      E S) := fun S i => by
    obtain ⟨l, hl⟩ := exists_ne i
    have e : nerveMap (timeIncl P (k + 1) S i) ≫ nerveMap (toFiberProd P (k + 1) S) ≫ E S =
        nerveMap Functor.Fiber.fiberInclusion ≫ timeSlice A (K := K) hl.symm ≫ G := by
      ext d y
      exact hE S d ((nerveMap ((𝟭 _).prod' ((Functor.const _).obj i))).app d y)
        ⟨.inl l, fun _ => hl.symm⟩
    exact e ▸ hmem hl.symm S
  let F := fun S => nerveMap (toFiberProd P (k + 1) S) ≫ E S
  let Q := fun S (H : nerve (P'.Fiber S) ⟶ V) => ∀ i, C S (nerveMap (timeIncl P (k + 1) S i) ≫ H)
  -- fillable on the product
  have hfill : IsFillable q P' (CategoryTheory.Prod.fst _ _ ⋙ τ) (timeClasses K A)
      (Set.range Sum.inr) G F Q :=
    { fA_comp := hGq
      F_comp := fun S => by simp only [F]; rw [Category.assoc, hEq]; rfl
      F_eq := fun S d x hx => (hE S d ((nerveMap (toFiberProd P (k + 1) S)).app d x) hx).symm
      mem_of_cartesian := by
        rintro (l | a) x x' φ R S f hφ hx
        · change x.2 ≠ l
          rw [place_eq_of_isStronglyCartesian P (k + 1) f φ]
          exact hx
        · have := isStronglyCartesian_fst P (k + 1) f φ
          exact hd.mem_of_cartesian a φ.1 f hx
      isCoCartesianEdge := by
        rintro _ ⟨a, rfl⟩ x x' φ R S f hφ hx hx'
        have := isStronglyCartesian_fst P (k + 1) f φ
        refine cast (congrArg (IsCoCartesianEdge q) ?_) (hd.isCoCartesianEdge a φ.1 f hx hx')
        refine Eq.trans (congrArg (fA.app (op ⦋1⦌)) (Subtype.ext ?_))
          (hA (op ⦋1⦌) (ComposableArrows.mk₁ φ) a fun i => by
          fin_cases i
          exacts [hx, hx']).symm
        exact (nerveMap_app_mk₁ (CategoryTheory.Prod.fst _ _) φ).symm
      push := fun {S S'} c g ω hω L hL hL₀ hLc i => by
        let c' : P.Fiber S ⥤ P.Fiber S' :=
          timeIncl P (k + 1) S i ⋙ c ⋙ toFiberProd P (k + 1) S' ⋙ CategoryTheory.Prod.fst _ _
        have hc : c' ⋙ timeIncl P (k + 1) S' i = timeIncl P (k + 1) S i ⋙ c := by
          refine fiberProd_functor_ext P (k + 1) rfl fun y => ?_
          have := hω ((timeIncl P (k + 1) S i).obj y)
          exact (place_eq_of_isStronglyCartesian P (k + 1) g
            (ω.app ((timeIncl P (k + 1) S i).obj y))).symm
        rw [← ι₁_comp_assoc]
        refine hd.push c' g
          (Functor.whiskerRight (Functor.whiskerLeft (timeIncl P (k + 1) S i) ω)
            (CategoryTheory.Prod.fst _ _))
          (fun y => by
            have := hω ((timeIncl P (k + 1) S i).obj y)
            exact isStronglyCartesian_fst P (k + 1) g (ω.app ((timeIncl P (k + 1) S i).obj y)))
          (nerveMap (timeIncl P (k + 1) S' i) ≫ F S') ?_ (hEC S' i) _ ?_ ?_ fun y => ?_
        · simp only [F]
          rw [Category.assoc, Category.assoc, hEq]
          rfl
        · rw [Category.assoc, hL, ← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy,
            nerveHomotopy_comp_nerveMap_eq_whiskerRight]
          exact (nerveHomotopy_comp_nerveMap_eq_whiskerRight (Functor.whiskerRight
            (Functor.whiskerLeft (timeIncl P (k + 1) S i) ω) (CategoryTheory.Prod.fst _ _)) τ).symm
        · rw [ι₀_comp_assoc, hL₀]
          exact congrArg (fun c => nerveMap c ≫ F S') hc.symm
        · rw [lift_whiskerRight_assoc, const_comp]
          exact hLc _
      fill := fun S m G' hG'q hG'last hG'Q hG'A => by
        let K₂ : Fin (k + 2) ⊕ Fin (m + 2) → Fin (k + 2) × Fin (m + 2) → Prop := fun o u =>
          o.elim (fun l => u.1 ≠ l) fun j => u.2 ≠ j
        let Ψ : P.Fiber S × (Fin (k + 2) × Fin (m + 2)) ⥤ P'.Fiber S × Fin (m + 2) :=
          ((CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _ ⋙
              CategoryTheory.Prod.fst _ _) ⋙ ofFiberProd P (k + 1) S).prod'
            (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _)
        let f : (chainsInSome (timeClasses K₂ (fibreClasses P A S)) : SSet.{u}) ⟶
            (chainsInSome (fillClasses P' (timeClasses K A) S (m + 1)) : SSet.{u}) :=
          Subcomplex.lift ((chainsInSome _).ι ≫ nerveMap Ψ) (by
            rintro d _ ⟨⟨x, (l | j) | a, hx⟩, rfl⟩
            exacts [⟨.inr (.inl l), hx⟩, ⟨.inl j, hx⟩, ⟨.inr (.inr a), hx⟩])
        obtain ⟨E', hE', hE'q⟩ := hd.final S K₂ (f ≫ G')
          (by rw [Category.assoc, hG'q]; rfl)
          (fun d x a h => (hG'A d ((nerveMap Ψ).app d x) (.inr a) ⟨a, rfl⟩ h).trans
            (hA d _ a h))
          (fun u => by
            obtain ⟨l, hl⟩ := exists_ne u.1
            exact ⟨.inl l, hl.symm⟩)
          (fun {u o} _ => hG'Q u.2 u.1)
          (fun {n} x hx {o} h => by
            have h₁ := eq_last_of_forall_exists (x ⋙ CategoryTheory.Prod.fst _ _)
              fun l => hx (.inl l)
            have h₂ := eq_last_of_forall_exists (x ⋙ CategoryTheory.Prod.snd _ _)
              fun j => hx (.inr j)
            have e : timeSlice (fibreClasses P A S) h ≫ f ≫ G' =
                nerveMap (timeIncl P (k + 1) S (x.obj (Fin.last n)).1) ≫
                  sliceAt P' (timeClasses K A) S m (x.obj (Fin.last n)).2 ≫ G' := rfl
            rw [e]
            change (x.obj (Fin.last n)).1 = _ at h₁
            change (x.obj (Fin.last n)).2 = _ at h₂
            rw [h₁, h₂, hG'last]
            obtain ⟨l, hl⟩ := exists_ne (Fin.last (k + 1))
            refine Eq.trans ?_ (hlast hl.symm S)
            ext d y
            exact hE S d ((nerveMap ((𝟭 _).prod'
              ((Functor.const _).obj (Fin.last (k + 1))))).app d y) ⟨.inl l, fun _ => hl.symm⟩)
        let Ψ' : P'.Fiber S × Fin (m + 2) ⥤ P.Fiber S × (Fin (k + 2) × Fin (m + 2)) :=
          (CategoryTheory.Prod.fst _ _ ⋙ toFiberProd P (k + 1) S ⋙
            CategoryTheory.Prod.fst _ _).prod'
          ((CategoryTheory.Prod.fst _ _ ⋙ toFiberProd P (k + 1) S ⋙
            CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.snd _ _))
        refine ⟨nerveMap Ψ' ≫ E', ?_, by rw [Category.assoc, hE'q]; rfl⟩
        ext d ⟨x, hx⟩
        have hx' : (nerveMap Ψ').app d x ∈
            (chainsInSome (timeClasses K₂ (fibreClasses P A S))).obj d := by
          obtain ⟨j | (l | a), hl⟩ := hx
          exacts [⟨.inl (.inr j), hl⟩, ⟨.inl (.inl l), hl⟩, ⟨.inr a, hl⟩]
        exact congrArg (fun φ => φ.app d ⟨_, hx'⟩) hE' }
  obtain ⟨G', hG'q, hG', -⟩ := exists_fibrewise_extension hq hfill
  exact ⟨G', hG', hG'q⟩

end FieldTheoryResults.DefectTriple

end
