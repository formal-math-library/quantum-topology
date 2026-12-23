/-
Transport to the fibre over the end of a chain.
-/
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Coreflections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Staircase
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The stairs at the end of a chain

Let `P : J ⥤ B` be fibred, `τ : J ⥤ D`, and let a map over `τ` be given on the chains in some
classes `A` and on each fibre.  The stairs of level last are the fibre over the end of the chain
times the places.  What is known on them is pushed along the cartesian arrows into this fibre,
filled there, and pulled back.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.fillClasses`, `FieldTheoryResults.DefectTriple.sliceAt`.
* `FieldTheoryResults.DefectTriple.IsFillable`: the conditions on the given maps.
* `FieldTheoryResults.DefectTriple.exists_endMap`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Over a transformation by identities, the map of a natural transformation is the nerve of
either functor. -/
theorem prod'_comp_transformationFunctor_of_eqToHom {J D : Type u} [Category.{0} J]
    [Category.{0} D] {F F' : J ⥤ D} (α : F ⟶ F') {C : Type*} [Category C] (t : C ⥤ Fin 2)
    (x : C ⥤ J) (h : ∀ c, ∃ e : F.obj (x.obj c) = F'.obj (x.obj c), α.app (x.obj c) = eqToHom e) :
    t.prod' x ⋙ transformationFunctor α = x ⋙ F' := by
  choose e he using h
  have hobj : ∀ c (ε : Fin 2),
      (transformationFunctor α).obj (ε, x.obj c) = F'.obj (x.obj c) := fun c ε => by
    fin_cases ε
    exacts [e c, rfl]
  refine CategoryTheory.Functor.ext (fun c => hobj c (t.obj c)) fun c c' f => ?_
  have key : ∀ (ε ε' : Fin 2) (u : ε ⟶ ε'),
      (transformationFunctor α).map
          (X := (ε, x.obj c)) (Y := (ε', x.obj c')) (u, x.map f) =
        eqToHom (hobj c ε) ≫ F'.map (x.map f) ≫ eqToHom (hobj c' ε').symm := by
    intro ε ε' u
    have hnat : F.map (x.map f) =
        eqToHom (e c) ≫ F'.map (x.map f) ≫ eqToHom (e c').symm := by
      have hn := α.naturality (x.map f)
      rw [he, he] at hn
      exact ((comp_eqToHom_iff (e c') _ _).1 hn).trans (Category.assoc _ _ _)
    fin_cases ε <;> fin_cases ε'
    · simp [transformationFunctor]
      exact (Category.id_comp _).trans hnat
    · simp [transformationFunctor, he]
      exact congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm
    · exact absurd (leOfHom u) (by decide)
    · simp [transformationFunctor]
      exact congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm
  exact key _ _ _

variable {D J B : Type u} [Category.{0} D] [Category.{0} J] [Category.{0} B] {V : SSet.{u}}
  (q : V ⟶ nerve D) (P : J ⥤ B) (τ : J ⥤ D) {ι : Type w} (A : ι → J → Prop)

/-- On a fibre times the places up to `k`: a missing place, or a class. -/
def fillClasses (S : B) (k : ℕ) : Fin (k + 1) ⊕ ι → P.Fiber S × Fin (k + 1) → Prop
  | .inl j => fun y => y.2 ≠ j
  | .inr a => fun y => A a y.1.1

/-- A fibre at one of at least two places misses a place. -/
def sliceAt (S : B) (k : ℕ) (i : Fin (k + 2)) :
    nerve (P.Fiber S) ⟶ (chainsInSome (fillClasses P A S (k + 1)) : SSet.{u}) :=
  Subcomplex.lift (nerveMap ((𝟭 _).prod' ((Functor.const _).obj i))) (by
    obtain ⟨j, hj⟩ := exists_ne i
    rintro d _ ⟨x, rfl⟩
    exact ⟨.inl j, fun _ => hj.symm⟩)

/-- Conditions on a map `fA` on the chains in some `A`, maps `F` on the fibres and a condition `Q`
on maps on the fibres: `A` is stable under cartesian arrows, which `fA` sends to coCartesian
ones in the classes of `R`, pushing along cartesian arrows gives maps with `Q`, and maps on a
fibre times places whose slices satisfy `Q` fill, when they end in `F` and are `fA` on the
classes of `R`. -/
structure IsFillable (R : Set ι) (fA : (chainsInSome A : SSet.{u}) ⟶ V)
    (F : ∀ S, nerve (P.Fiber S) ⟶ V)
    (Q : ∀ S, (nerve (P.Fiber S) ⟶ V) → Prop) : Prop where
  /-- `fA` lies over `τ`. -/
  fA_comp : fA ≫ q = (chainsInSome A).ι ≫ nerveMap τ
  /-- The maps on the fibres lie over `τ`. -/
  F_comp : ∀ S, F S ≫ q = nerveMap (Functor.Fiber.fiberInclusion ⋙ τ)
  /-- They are `fA` on the chains in `A`. -/
  F_eq : ∀ S d (x : (nerve (P.Fiber S)).obj d)
    (hx : (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ (chainsInSome A).obj d),
    fA.app d ⟨_, hx⟩ = (F S).app d x
  /-- `A` is stable under cartesian arrows. -/
  mem_of_cartesian : ∀ a {x x' : J} (φ : x ⟶ x') {R S : B} (f : R ⟶ S)
    [P.IsStronglyCartesian f φ], A a x' → A a x
  /-- In the classes of `R`, `fA` sends cartesian arrows to coCartesian ones. -/
  isCoCartesianEdge : ∀ a ∈ R, ∀ {x x' : J} (φ : x ⟶ x') {R S : B} (f : R ⟶ S)
    [P.IsStronglyCartesian f φ] (hx : A a x) (hx' : A a x'),
    IsCoCartesianEdge q (fA.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ φ, a, fun i => by
      fin_cases i
      exacts [hx, hx']⟩)
  /-- Pushing along cartesian arrows gives maps with `Q`. -/
  push : ∀ {S S' : B} (c : P.Fiber S ⥤ P.Fiber S') (g : S' ⟶ S)
    (ω : c ⋙ Functor.Fiber.fiberInclusion ⟶ Functor.Fiber.fiberInclusion),
    (∀ y, P.IsStronglyCartesian g (ω.app y)) →
    ∀ L : nerve (P.Fiber S) ⊗ Δ[1] ⟶ V, L ≫ q = nerveHomotopy ω ≫ nerveMap τ →
      ι₀ ≫ L = nerveMap c ≫ F S' →
      (∀ y : (nerve (P.Fiber S)) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ L))) →
      Q S (ι₁ ≫ L)
  /-- Maps with slices in `Q` that end in `F` fill. -/
  fill : ∀ (S : B) (k : ℕ)
    (G : (chainsInSome (fillClasses P A S (k + 1)) : SSet.{u}) ⟶ V),
    G ≫ q = (chainsInSome _).ι ≫
      nerveMap (CategoryTheory.Prod.fst _ _ ⋙ Functor.Fiber.fiberInclusion ⋙ τ) →
    sliceAt P A S k (Fin.last _) ≫ G = F S →
    (∀ i, Q S (sliceAt P A S k i ≫ G)) →
    (∀ d (x : (nerve (P.Fiber S × Fin (k + 2))).obj d) (a : ι), a ∈ R → ∀
      (h : ∀ i, A a ((x : ComposableArrows _ d.unop.len).obj i).1.1),
      G.app d ⟨x, .inr a, h⟩ = fA.app d ⟨(nerveMap (CategoryTheory.Prod.fst _ _ ⋙
        Functor.Fiber.fiberInclusion)).app d x, a, h⟩) →
    ∃ G' : nerve (P.Fiber S × Fin (k + 2)) ⟶ V, (chainsInSome _).ι ≫ G' = G ∧
      G' ≫ q = nerveMap (CategoryTheory.Prod.fst _ _ ⋙ Functor.Fiber.fiberInclusion ⋙ τ)

variable {P A}

/-- Chains over a chain in `B` that miss one of its places lie in `T`. -/
def ContainsMissing (T : (nerve J).Subcomplex) {n : ℕ} (σ : ComposableArrows B n) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (x : ComposableArrows J d.unop.len)
    (θ : ComposableArrows (Fin (n + 1)) d.unop.len), x ⋙ P = θ ⋙ σ →
      ∀ j, (∀ i, θ.obj i ≠ j) → (x : (nerve J).obj d) ∈ T.obj d

variable {n : ℕ} {σ : ComposableArrows B n}

/-- With another place, the fibre over a place lies in `T`. -/
theorem ContainsMissing.mem_fibre {T : (nerve J).Subcomplex} (hT : ContainsMissing (P := P) T σ)
    {j j' : Fin (n + 1)} (hne : j ≠ j') (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows (P.Fiber (σ.obj j)) d.unop.len) :
    (x ⋙ Functor.Fiber.fiberInclusion : ComposableArrows J d.unop.len) ∈ T.obj d :=
  hT d _ ((Functor.const _).obj j)
    ((congrArg (x ⋙ ·) Functor.Fiber.fiberInclusion_comp_eq_const).trans
      (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp)) j' fun _ => hne

namespace Stair

/-- Functors to the stairs are determined by the steps and the places. -/
theorem functor_ext {C : Type*} [Category C] {F G : C ⥤ Stair P σ}
    (hJ : F ⋙ toStep P σ = G ⋙ toStep P σ) (hi : F ⋙ toPlace P σ = G ⋙ toPlace P σ) : F = G := by
  have hobj : ∀ c, F.obj c = G.obj c := fun c =>
    ObjectProperty.FullSubcategory.ext
      (Prod.ext (Functor.congr_obj hJ c) (Functor.congr_obj hi c))
  refine CategoryTheory.Functor.ext hobj fun c c' f => ObjectProperty.hom_ext _ ?_
  refine Prod.ext ((Functor.congr_hom hJ f).trans ?_) (Subsingleton.elim _ _)
  simp

end Stair

variable (P σ)

/-- The fibre over the end, at the places, as stairs. -/
def endStair : P.Fiber (σ.obj (Fin.last n)) × Fin (n + 1) ⥤ Stair P σ where
  obj y := ⟨(⟨y.1.1, Fin.last n, y.1.2⟩, y.2), Fin.le_last _⟩
  map f := ObjectProperty.homMk (⟨f.1.1, le_rfl, by rw [chainArrow_refl]; exact f.1.2⟩, f.2)

/-- The stairs of level last, in the fibre over the end at their places. -/
def stairEnd : ObjectProperty.FullSubcategory (fun s : Stair P σ => s.step.level = Fin.last n) ⥤
    P.Fiber (σ.obj (Fin.last n)) × Fin (n + 1) where
  obj s := (⟨s.obj.step.obj, s.obj.step.over_.trans (congrArg σ.obj s.property)⟩, s.obj.place)
  map {s t} g := (⟨g.hom.hom.1.1, by
    obtain ⟨h, hf⟩ := g.hom.hom.1.2
    refine IsHomLift.of_fac' P _ _ (s.obj.step.over_.trans (congrArg σ.obj s.property))
      (t.obj.step.over_.trans (congrArg σ.obj t.property))
      ((IsHomLift.fac' P (chainArrow σ h) g.hom.hom.1.1).trans ?_)
    dsimp only [chainArrow]
    rw [Subsingleton.elim (homOfLE h) (eqToHom (s.property.trans t.property.symm)),
      eqToHom_map]
    simp⟩, g.hom.hom.2)

/-- Both ways give the inclusion. -/
theorem stairEnd_comp_endStair : stairEnd P σ ⋙ endStair P σ = ObjectProperty.ι _ := by
  refine Stair.functor_ext (Step.functor_ext rfl ?_) rfl
  exact CategoryTheory.Functor.ext (fun s => s.property.symm) fun _ _ _ => Subsingleton.elim _ _

variable {P σ} [P.IsFibered]

/-- A stair whose chosen arrow ends in a class has its pullback there. -/
theorem mem_class_pullback {R fA F Q} (hd : IsFillable q P τ A R fA F Q) {a : ι} (s : Stair P σ)
    (h : A a s.step.obj) : A a ((Stair.pullback P σ).obj s) :=
  show A a (Stair.pullbackObj s) from
    hd.mem_of_cartesian a (Stair.pullbackArrow s) (chainArrow σ s.property) h

variable {q τ}

/-- **The stairs of level last.**  A map on `T` gives one on these stairs, which is the given one
on the chains that miss a place or lie in `A`. -/
theorem exists_endMap (hq : IsCoCartesianFibration q) {m : ℕ} (σ : ComposableArrows B (m + 1))
    {R fA F Q} (hd : IsFillable q P τ A R fA F Q) {T : (nerve J).Subcomplex}
    (G : (T : SSet.{u}) ⟶ V) (hGq : G ≫ q = T.ι ≫ nerveMap τ) (hAT : chainsInSome A ≤ T)
    (hGA : Subcomplex.homOfLE hAT ≫ G = fA)
    (hGF : ∀ S d (x : (nerve (P.Fiber S)).obj d)
      (hx : (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ T.obj d),
      G.app d ⟨_, hx⟩ = (F S).app d x)
    (hT : ContainsMissing (P := P) T σ) :
    ∃ H : (chainsIn (fun s : Stair P σ => s.step.level = Fin.last _) : SSet.{u}) ⟶ V,
      H ≫ q = (chainsIn _).ι ≫ nerveMap (Stair.pullback P σ ⋙ τ) ∧
      ∀ d (x : (nerve (Stair P σ)).obj d) (hx : x ∈ (chainsIn _).obj d)
        (hx' : (nerveMap (Stair.pullback P σ)).app d x ∈ T.obj d),
        ((∃ j, ∀ i, ((x : ComposableArrows _ d.unop.len).obj i).place ≠ j) ∨
          ∃ a, ∀ i, A a ((x : ComposableArrows _ d.unop.len).obj i).step.obj) →
        H.app d ⟨x, hx⟩ = G.app d ⟨_, hx'⟩ := by
  have : InnerFibration q := hq.1
  subst hGA
  let S := σ.obj (Fin.last (m + 1))
  let incl : P.Fiber S ⥤ J := Functor.Fiber.fiberInclusion
  let fstJ : P.Fiber S × Fin (m + 2) ⥤ J := CategoryTheory.Prod.fst _ _ ⋙ incl
  let Φ : P.Fiber S × Fin (m + 2) ⥤ J := endStair P σ ⋙ Stair.pullback P σ
  let η : Φ ⟶ fstJ := Functor.whiskerLeft (endStair P σ) (Stair.pullbackMap P σ)
  let Y₁ := chainsInSome (fillClasses P A S (m + 1))
  -- a place is missing or a class is kept
  have hY₁ : ∀ d (x : (nerve _).obj d), x ∈ Y₁.obj d → (nerveMap Φ).app d x ∈ T.obj d := by
    rintro d x ⟨j | a, hx⟩
    · exact hT d _ ((x : ComposableArrows _ d.unop.len) ⋙ CategoryTheory.Prod.snd _ _)
        (congrArg ((x : ComposableArrows _ d.unop.len) ⋙ endStair P σ ⋙ ·)
          (Stair.pullback_comp P σ)) j hx
    · exact hAT d ⟨a, fun i => mem_class_pullback q τ hd _ (hx i)⟩
  let g : (Y₁ : SSet.{u}) ⟶ V :=
    Subcomplex.lift (Y₁.ι ≫ nerveMap Φ) (by rintro d _ ⟨x, rfl⟩; exact hY₁ d x.1 x.2) ≫ G
  have hgq : g ≫ q = Y₁.ι ≫ nerveMap Φ ≫ nerveMap τ := by
    simp only [g]
    rw [Category.assoc, hGq]
    rfl
  -- prescribed on `A` and at the last place
  let K₀ := chainsInSome fun (o : Option R) (y : P.Fiber S × Fin (m + 2)) =>
    o.elim (y.2 = Fin.last _) fun a => A a.1 y.1.1
  have hK₀ : K₀ ≤ Y₁ := by
    rintro d x ⟨_ | a, hx⟩
    · exact ⟨.inl 0, fun i => (hx i).trans_ne Fin.last_pos.ne'⟩
    · exact ⟨.inr a, hx⟩
  have hlast : ∀ y : P.Fiber S × Fin (m + 2), y.2 = Fin.last _ →
      ∃ e : Φ.obj y = fstJ.obj y, η.app y = eqToHom e := fun y hy =>
    Stair.pullbackArrow_eq ((endStair P σ).obj y) hy
  have hmem : ∀ d (x : (K₀ : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      (nerveHomotopy η).app d (x.1, t) ∈ T.obj d := by
    rintro d ⟨x, _ | a, hx⟩ t
    · rw [show (nerveHomotopy η).app d (x, t) = (nerveMap fstJ).app d x from
        prod'_comp_transformationFunctor_of_eqToHom η _ _ fun i => hlast _ (hx i)]
      exact hT.mem_fibre (Fin.last_pos.ne' : Fin.last (m + 1) ≠ 0) d
        ((x : ComposableArrows _ d.unop.len) ⋙ CategoryTheory.Prod.fst _ _)
    · refine hAT d ⟨a, fun i => ?_⟩
      have key : ∀ (ε : Fin 2) (y : P.Fiber S × Fin (m + 2)), A a y.1.1 →
          A a ((transformationFunctor η).obj (ε, y)) := fun ε y hy => by
        fin_cases ε
        exacts [mem_class_pullback q τ hd ((endStair P σ).obj y) hy, hy]
      exact key _ _ (hx i)
  let g₀ : (K₀ : SSet.{u}) ⊗ Δ[1] ⟶ V :=
    Subcomplex.lift (K₀.ι ▷ Δ[1] ≫ nerveHomotopy η)
      (by rintro d _ ⟨⟨x, t⟩, rfl⟩; exact hmem d x t) ≫ G
  have hg₀q : g₀ ≫ q = K₀.ι ▷ Δ[1] ≫ nerveHomotopy η ≫ nerveMap τ := by
    simp only [g₀]
    rw [Category.assoc, hGq]
    rfl
  have hι₀ : ∀ d (x : (K₀ : SSet.{u}).obj d),
      (nerveHomotopy η).app d ((ι₀ : (K₀ : SSet.{u}) ⟶ _).app d x |>.map (·.1) id) =
        (nerveMap Φ).app d x.1 := fun d x =>
    congrArg (fun f => f.app d x.1) (ι₀_nerveHomotopy η)
  have hι₁ : ∀ d (x : (K₀ : SSet.{u}).obj d),
      (nerveHomotopy η).app d ((ι₁ : (K₀ : SSet.{u}) ⟶ _).app d x |>.map (·.1) id) =
        (nerveMap fstJ).app d x.1 := fun d x =>
    congrArg (fun f => f.app d x.1) (ι₁_nerveHomotopy η)
  -- the components at the last place are degenerate
  have hdeg : ∀ (k : (K₀ : SSet.{u}) _⦋0⦌),
      ((k.1 : ComposableArrows (P.Fiber S × Fin (m + 2)) 0).obj 0).2 = Fin.last _ →
      ∃ v : V _⦋0⦌,
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g₀) = V.σ 0 v := fun k hk => by
    let y := (k.1 : ComposableArrows (P.Fiber S × Fin (m + 2)) 0)
    have hy : (nerveMap fstJ).app _ k.1 ∈ T.obj (op ⦋0⦌) := by
      rw [← hι₁]
      exact hmem _ k _
    refine ⟨G.app _ ⟨_, hy⟩, (component_eq_app_σ g₀ k).trans
      (Eq.trans ?_ (NatTrans.naturality_apply G _ ⟨_, hy⟩))⟩
    refine congrArg (G.app _) (Subtype.ext ?_)
    refine (prod'_comp_transformationFunctor_of_eqToHom η _ _ fun i => hlast _ ?_).trans
      (NatTrans.naturality_apply (nerveMap fstJ) _ k.1)
    change ((k.1 : ComposableArrows _ 0).obj ((SimplexCategory.σ (0 : Fin 1)).toOrderHom i)).2 = _
    rw [show (SimplexCategory.σ (0 : Fin 1)).toOrderHom i = 0 from
      Subsingleton.elim (α := Fin 1) _ _]
    exact hk
  have hg₀c : ∀ k : (K₀ : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g₀)) := by
    rintro ⟨k, hk⟩
    obtain ⟨_ | a, hk'⟩ := hk
    · obtain ⟨v, hv⟩ := hdeg ⟨k, none, hk'⟩ (hk' 0)
      exact hv ▸ isCoCartesianEdge_σ_zero hq.1 v
    · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective k
      have h := hd.isCoCartesianEdge a.1 a.2 (Stair.pullbackArrow ((endStair P σ).obj y))
        (chainArrow σ ((endStair P σ).obj y).property)
        (mem_class_pullback q τ hd ((endStair P σ).obj y) (hk' 0)) (hk' 0)
      refine cast (congrArg (IsCoCartesianEdge q)
        (Eq.trans ?_ (component_eq_app_σ g₀ _).symm)) h
      refine congrArg (G.app _) (Subtype.ext ?_)
      exact (((component_eq_app_σ (nerveHomotopy η) (nerveEquiv.symm y)).symm.trans
        (component_nerveHomotopy η y))).symm
  obtain ⟨L, hLq, hLK, hL₀, hLc⟩ := hq.exists_coCartesian_homotopy_of_mono
    (Subcomplex.homOfLE hK₀) g (Y₁.ι ▷ Δ[1] ≫ nerveHomotopy η ≫ nerveMap τ) g₀
    (by rw [hgq, ι₀_comp_assoc, ι₀_nerveHomotopy_assoc])
    (by rw [hg₀q, ← comp_whiskerRight_assoc]; rfl)
    (by
      ext d x
      exact congrArg (G.app d) (Subtype.ext (hι₀ d x)))
    hg₀c
  -- the end fills
  let E : (Y₁ : SSet.{u}) ⟶ V := ι₁ ≫ L
  have hEq : E ≫ q = Y₁.ι ≫ nerveMap (fstJ ⋙ τ) := by
    simp only [E]
    rw [Category.assoc, hLq, ι₁_comp_assoc, ι₁_nerveHomotopy_assoc]
    rfl
  have hEK : ∀ d (x : (K₀ : SSet.{u}).obj d)
      (hx : (nerveMap fstJ).app d x.1 ∈ T.obj d),
      E.app d ⟨x.1, hK₀ d x.2⟩ = G.app d ⟨_, hx⟩ := fun d x hx => by
    refine Eq.trans ?_ (congrArg (G.app d)
      (Subtype.ext (hι₁ d x) : (⟨_, hmem d x _⟩ : (T : SSet.{u}).obj d) = ⟨_, hx⟩))
    exact congrArg (fun f => f.app d ((ι₁ : (K₀ : SSet.{u}) ⟶ _).app d x)) hLK
  have hlastSlice : sliceAt P A S m (Fin.last _) ≫ E = F S := by
    ext d x
    exact (hEK d ⟨(nerveMap ((𝟭 _).prod' ((Functor.const _).obj (Fin.last _)))).app d x,
      none, fun _ => rfl⟩ (hT.mem_fibre (Fin.last_pos.ne' : Fin.last (m + 1) ≠ 0) d x)).trans
        (hGF S d x _)
  have hEA : ∀ d (x : (nerve (P.Fiber S × Fin (m + 2))).obj d) (a : ι), a ∈ R → ∀
      (h : ∀ i, A a ((x : ComposableArrows _ d.unop.len).obj i).1.1),
      E.app d ⟨x, .inr a, h⟩ =
        (Subcomplex.homOfLE hAT ≫ G).app d ⟨(nerveMap fstJ).app d x, a, h⟩ := fun d x a ha h => by
    exact hEK d ⟨x, some ⟨a, ha⟩, h⟩ _
  have hQ : ∀ i, Q S (sliceAt P A S m i ≫ E) := fun i => by
    let sl : P.Fiber S ⥤ P.Fiber S × Fin (m + 2) := (𝟭 _).prod' ((Functor.const _).obj i)
    let c : P.Fiber S ⥤ P.Fiber (σ.obj i) := Functor.Fiber.inducedFunctor (F := sl ⋙ Φ) (by
      refine (congrArg (sl ⋙ endStair P σ ⋙ ·) (Stair.pullback_comp P σ)).trans ?_
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
        simp [sl, endStair]; rfl)
    have hω : (nerveMap sl ▷ Δ[1]) ≫ nerveHomotopy η =
        nerveHomotopy (Functor.whiskerLeft sl η) := by
      refine cylinder_hom_ext ?_ ?_ fun x => ?_
      · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, ι₀_nerveHomotopy]; rfl
      · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, ι₁_nerveHomotopy]; rfl
      · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
        refine ((component_eq_app_σ _ _).symm.trans ?_).trans (component_eq_app_σ _ _)
        rw [lift_whiskerRight_assoc]
        erw [const_comp]
        exact (component_nerveHomotopy η (sl.obj y)).trans
          (component_nerveHomotopy (Functor.whiskerLeft sl η) y).symm
    have e : sliceAt P A S m i ≫ E = ι₁ ≫ (sliceAt P A S m i ▷ Δ[1]) ≫ L := by
      rw [ι₁_comp_assoc]
    rw [e]
    refine hd.push c (chainArrow σ (Fin.le_last i)) (Functor.whiskerLeft sl η)
      (fun y => Stair.isStronglyCartesian_pullbackArrow ((endStair P σ).obj (y, i))) _ ?_ ?_
      fun y => ?_
    · rw [Category.assoc, hLq, ← comp_whiskerRight_assoc]
      change nerveMap sl ▷ Δ[1] ≫ nerveHomotopy η ≫ nerveMap τ = _
      rw [← Category.assoc, hω]
      rfl
    · rw [ι₀_comp_assoc, hL₀]
      ext d x
      exact hGF (σ.obj i) d ((nerveMap c).app d x) _
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hLc _
  obtain ⟨E', hE', hE'q⟩ := hd.fill S m E hEq hlastSlice hQ hEA
  -- pull back
  have hvert : ∀ y : (nerve (P.Fiber S × Fin (m + 2))) _⦋0⦌, y ∈ Y₁.obj (op ⦋0⦌) := fun y => by
    obtain ⟨j, hj⟩ := exists_ne ((y : ComposableArrows _ 0).obj 0).2
    exact ⟨.inl j, fun i => by
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
      exact hj.symm⟩
  obtain ⟨l, hlY, hl₁, hlq⟩ := exists_lift_homotopy_one Y₁ hvert ((β_ _ _).hom ≫ L) E'
    ((β_ _ _).hom ≫ nerveHomotopy η ≫ nerveMap τ)
    (by
      ext d x
      exact (congrArg (fun f => f.app d x) hE').symm)
    (by rw [Category.assoc, hLq, BraidedCategory.braiding_naturality_right_assoc])
    (by
      ext d x
      exact (congrArg (fun f => f.app d x) hE'q).trans
        (congrArg (fun f => (nerveMap τ).app d (f.app d x)) (ι₁_nerveHomotopy η)).symm)
    fun k b _ hb => by
    have hl : ((b : ComposableArrows _ (k + 1)).obj (Fin.last _)).2 = Fin.last _ :=
      le_antisymm (Fin.le_last _) (by
        by_contra hne
        exact hb ⟨.inl (Fin.last _), fun i e =>
          hne (e ▸ leOfHom ((b : ComposableArrows _ (k + 1)).map (homOfLE (Fin.le_last i))).2)⟩)
    let b₀ : (Y₁ : SSet.{u}) _⦋0⦌ :=
      ⟨(nerve _).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op b, hvert _⟩
    let k₀ : (K₀ : SSet.{u}) _⦋0⦌ := ⟨b₀.1, none, fun _ => hl⟩
    obtain ⟨v, hv⟩ := hdeg k₀ hl
    refine ⟨(Edge.InvStruct.invStructId v).ofEq (hv.symm.trans (congrArg SSet.yonedaEquiv ?_))⟩
    rw [← hLK, lift_whiskerRight_assoc, const_comp]
    rfl
  let N := chainsIn fun s : Stair P σ => s.step.level = Fin.last _
  let toY : (N : SSet.{u}) ⟶ nerve (P.Fiber S × Fin (m + 2)) :=
    { app := fun d => ↾fun x => ObjectProperty.lift _ (x.1 : ComposableArrows _ d.unop.len)
        (fun i => x.2.choose_spec i) ⋙ stairEnd P σ }
  have htoY : toY ≫ nerveMap (endStair P σ) = N.ι := by
    ext d x
    exact congrArg (ObjectProperty.lift _ (x.1 : ComposableArrows _ d.unop.len)
      (fun i => x.2.choose_spec i) ⋙ ·) (stairEnd_comp_endStair P σ)
  refine ⟨toY ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hlq, ← htoY, Category.assoc]
    congr 1
    ext d x
    exact congrArg (fun f => (nerveMap τ).app d (f.app d x)) (ι₀_nerveHomotopy η)
  · intro d x hx hx' hcase
    let y := toY.app d ⟨x, hx⟩
    have hy : (nerveMap (endStair P σ)).app d y = x := congrArg (fun f => f.app d ⟨x, hx⟩) htoY
    have hyY : y ∈ Y₁.obj d := by
      rcases hcase with ⟨j, hj⟩ | ⟨a, ha⟩
      exacts [⟨.inl j, hj⟩, ⟨.inr a, ha⟩]
    refine (congrArg (fun f => f.app d
      ((stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), ⟨y, hyY⟩) :
        ((Δ[1] : SSet.{u}) ⊗ (Y₁ : SSet.{u})).obj d)) hlY).trans ?_
    refine (congrArg (fun f => f.app d ⟨y, hyY⟩) hL₀).trans ?_
    exact congrArg (G.app d) (Subtype.ext (congrArg ((nerveMap (Stair.pullback P σ)).app d) hy))

end FieldTheoryResults.DefectTriple

end
