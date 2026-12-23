import Canon.Bridge.Proofs.InfinityCat.NerveCone.Cylinder
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitPreservation

/-!
# Colimit cocones and colimit cones on nerves

A cone on a category `K` restricts along the cylinder to a cocone.  If this is a colimit cocone
in a quasicategory, then the cone is a colimit cone over the point: a map on the rim of
`K ⋆ [r + 1]` extends, first to the prism by the extension of cones from a colimit cocone, then
to the cylinder category, and so to the join (Lurie, *Higher topos theory*,
Proposition 4.2.1.2).  Conversely every cocone comes from a cone, which is a colimit cocone after
the maps after which the cocone is one.

## Main definitions and results

* `InfinityCat.NerveCone.cylinder`: the cylinder on the cone.
* `InfinityCat.NerveCone.exists_extension_of_isColimitCocone`: fillers of rims.
* `InfinityCat.NerveCone.isColimitOver_of_isColimitCocone`: colimit cones over a point.
* `InfinityCat.NerveCone.exists_cone`: the cone of a cocone.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable (K : Type u) [Category.{v} K] (r : ℕ)

/-- The prism `(nerve K ⊗ Δ[r]) ⊗ Δ[1]` in the nerve of the product of categories. -/
def prism : (nerve K ⊗ Δ[r]) ⊗ Δ[1] ⟶ nerve ((K × Fin (r + 1)) × Fin 2) where
  app _ := ↾fun p ↦
    (p.1.1.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv p.1.2)).toFunctor).prod'
      (SimplexCategory.toCat.map (stdSimplex.objEquiv p.2)).toFunctor
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A chain of the nerve as a simplex of the prism. -/
def unprism : nerve ((K × Fin (r + 1)) × Fin 2) ⟶ (nerve K ⊗ Δ[r]) ⊗ Δ[1] where
  app _ := ↾fun P ↦ ((P ⋙ CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _,
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        (P ⋙ CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _).toOrderHom)),
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (P ⋙ CategoryTheory.Prod.snd _ _).toOrderHom))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A chain is recovered from its coordinates in the prism. -/
theorem unprism_prism : unprism K r ≫ prism K r = 𝟙 _ := by
  ext n P
  rfl

/-- A simplex of the prism is recovered from its chain. -/
theorem prism_unprism : prism K r ≫ unprism K r = 𝟙 _ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  exact Prod.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
    (stdSimplex.ext _ _ fun _ ↦ rfl)

/-- The chain of the last copy. -/
abbrev rightChain : Δ[r] ⟶ nerve (Join K (Fin (r + 1))) :=
  SSet.yonedaEquiv.symm (Join.inclRight K (Fin (r + 1)) : ComposableArrows _ r)

/-- The prism folded onto the join. -/
abbrev fat : (nerve K ⊗ Δ[r]) ⊗ Δ[1] ⟶ nerve (Join K (Fin (r + 1))) :=
  prism K r ≫ nerveMap (Cyl.topIncl ⋙ Cyl.foldFirst (K := K) (r := r))

/-- The cylinder on the cone. -/
abbrev cylinder : nerve K ⊗ Δ[1] ⟶ nerve (Join K (Fin 1)) :=
  lift (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (snd _ _) ≫ fat K 0

/-- The value of a chain of the cylinder category. -/
def coordMap : nerve (Cyl K r) ⟶ Δ[r] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk (x ⋙ Cyl.coord (K := K) (r := r)).toOrderHom)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

variable {K r}

/-- The value of an object of the prism. -/
theorem coord_topObj : ∀ a : (K × Fin (r + 1)) × Fin 2,
    (Cyl.coord (K := K) (r := r)).obj (Cyl.topObj a) = a.1.2
  | (_, 0) => rfl
  | (_, 1) => rfl

/-- The level `0` of the prism. -/
abbrev zeroSect : K × Fin (r + 1) ⥤ (K × Fin (r + 1)) × Fin 2 :=
  (𝟭 _).prod' ((Functor.const _).obj 0)

/-- The level `1` moves down to the level `0`. -/
theorem oneSect_topIncl_lower :
    Cyl.oneSect (K := K) (r := r) ⋙ Cyl.topIncl ⋙ Cyl.lower (K := K) (r := r) =
      zeroSect (K := K) (r := r) ⋙ Cyl.topIncl := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b f ↦ ?_
  rfl

/-- Folding both levels of the prism. -/
theorem topIncl_foldBoth :
    Cyl.topIncl (K := K) (r := r) ⋙ Cyl.foldBoth =
      CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙ Join.inclLeft K _ := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨a, e⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨a, e⟩ ⟨b, e'⟩ f
    have h := leOfHom f.2
    match e, e' with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
    | 1, 1 => rfl

/-- The folded prism at the level `1`. -/
theorem oneSect_topIncl_foldFirst :
    Cyl.oneSect (K := K) (r := r) ⋙ Cyl.topIncl ⋙ Cyl.foldFirst =
      CategoryTheory.Prod.snd _ _ ⋙ Join.inclRight K _ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- The folded prism at the level `0`. -/
theorem zeroSect_topIncl_foldFirst :
    zeroSect (K := K) (r := r) ⋙ Cyl.topIncl ⋙ Cyl.foldFirst =
      CategoryTheory.Prod.fst _ _ ⋙ Join.inclLeft K _ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- The cone at the vertex `0` in the folded prism. -/
theorem topIncl_foldFirst_inclZero (r : ℕ) :
    Cyl.topIncl (K := K) (r := 0) ⋙ Cyl.foldFirst ⋙ inclZero K r =
      (Functor.prod (Functor.prod (𝟭 K) ((Functor.const (Fin 1)).obj (0 : Fin (r + 1))))
        (𝟭 (Fin 2)))
        ⋙ Cyl.topIncl ⋙ Cyl.foldFirst := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨⟨k, i⟩, e⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨⟨k, i⟩, e⟩ ⟨⟨k', i'⟩, e'⟩ f
    have h := leOfHom f.2
    match e, e' with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
    | 1, 1 => rfl

/-- The cylinder on the cone ends at the apex. -/
theorem ι₁_cylinder : ι₁ ≫ cylinder K = SSet.const (rightVertex K 0 0) := by
  ext ⟨⟨d⟩⟩ σ
  refine (congrArg (fun Φ : K × Fin (0 + 1) ⥤ Join K (Fin (0 + 1)) ↦
    ((σ : ComposableArrows K d).prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K ⟶ Δ[0]).app _ σ))).toFunctor ⋙ Φ :
        ComposableArrows _ d)) (oneSect_topIncl_foldFirst (K := K) (r := 0))).trans ?_
  exact CategoryTheory.Functor.hext
    (fun _ ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _))
    fun _ _ _ ↦ HEq.rfl

/-- A chain avoiding the level `0` folds to its values. -/
theorem comp_foldFirst_eq {d : ℕ} (x : ComposableArrows (Cyl K r) d)
    (h : ∀ l k i, x.obj l ≠ CylObj.zero k i) :
    x ⋙ Cyl.foldFirst (K := K) (r := r) =
      x ⋙ Cyl.coord (K := K) (r := r) ⋙ Join.inclRight K _ := by
  have key : ∀ z : Cyl K r, (∀ k i, z ≠ CylObj.zero k i) →
      Cyl.foldFirst.obj z = Join.right ((Cyl.coord (K := K) (r := r)).obj z) := by
    rintro (a | a | a) hz
    exacts [absurd rfl (hz _ _), rfl, rfl]
  have key' : ∀ {y z : Cyl K r} (f : y ⟶ z), (∀ k i, y ≠ CylObj.zero k i) →
      (∀ k i, z ≠ CylObj.zero k i) →
        HEq ((Cyl.foldFirst (K := K) (r := r)).map f)
          ((Cyl.coord (K := K) (r := r) ⋙ Join.inclRight K _).map f) := by
    rintro (a | a | a) (b | b | b) f hy hz
    all_goals first
      | exact absurd rfl (hy _ _)
      | exact absurd rfl (hz _ _)
      | exact (Join.false_of_right_to_left f.hom.1).elim
      | rfl
  exact CategoryTheory.Functor.hext (fun l ↦ key _ (h l)) fun _ _ g ↦ key' (x.map g) (h _) (h _)

/-- A chain that misses a value folds into the rim. -/
theorem foldFirst_mem_rim {d : ℕ} (x : ComposableArrows (Cyl K (r + 1)) d)
    (hx : x ∈ (Cyl.miss : (nerve (Cyl K (r + 1))).Subcomplex).obj (op ⦋d⦌)) :
    (x ⋙ Cyl.foldFirst (K := K) (r := r + 1) : ComposableArrows (Join K (Fin (r + 2))) d) ∈
      (rim K (r + 1)).obj (op ⦋d⦌) := by
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, fun l ↦ ?_⟩
  have h := hi l
  change Cyl.foldFirst.obj (x.obj l) ≠ _
  generalize x.obj l = z at h
  rcases z with a | a | a
  · exact nofun
  · exact fun e ↦ h (Join.right.inj e)
  · exact fun e ↦ h (Join.right.inj e)

/-- **Maps on rims extend when the cone at the vertex `0` is a colimit cocone.** -/
theorem exists_extension_of_isColimitCocone {C : SSet.{max u v}} [Quasicategory C]
    (f : (rim K (r + 1) : SSet.{max u v}) ⟶ C)
    (hx : IsColimitCocone (cylinder K ≫ toRim r ≫ f)
      ((toRim r ≫ f).app _ (rightVertex K 0 0))) :
    ∃ G : nerve (Join K (Fin (r + 2))) ⟶ C, (rim K (r + 1)).ι ≫ G = f := by
  let B : (Δ[r + 1] : SSet.{max u v}).Subcomplex := ∂Δ[r + 1]
  have hB : ∀ {d} (s : (B : SSet.{max u v}).obj d), ∃ j, ∀ l, stdSimplex.asOrderHom s.1 l ≠ j :=
    fun s ↦ not_forall.1 s.2 |>.imp fun j hj l h ↦ hj ⟨l, h⟩
  -- the maps on the prism over the boundary
  let left : nerve K ⟶ (rim K (r + 1) : SSet.{max u v}) :=
    Subcomplex.lift (nerveMap (Join.inclLeft K (Fin (r + 2)))) (by
      rintro d _ ⟨x, rfl⟩
      exact ⟨0, fun l ↦ nofun⟩)
  let G₀ : (nerve K ⊗ (B : SSet.{max u v})) ⊗ Δ[1] ⟶ (rim K (r + 1) : SSet.{max u v}) :=
    Subcomplex.lift ((nerve K ◁ B.ι) ▷ Δ[1] ≫ fat K (r + 1)) (by
      rintro ⟨⟨d⟩⟩ _ ⟨⟨⟨σ, s⟩, e⟩, rfl⟩
      obtain ⟨j, hj⟩ := hB s
      refine foldFirst_mem_rim ((prism K (r + 1)).app (op ⦋d⦌) ((σ, s.1), e) ⋙ Cyl.topIncl)
        ⟨j, fun l ↦ ?_⟩
      exact fun h ↦ hj l ((coord_topObj _).symm.trans h))
  let v₀ : (B : SSet.{max u v}) ⟶ (rim K (r + 1) : SSet.{max u v}) :=
    Subcomplex.lift (B.ι ≫ rightChain K (r + 1)) (by
      rintro d _ ⟨s, rfl⟩
      obtain ⟨j, hj⟩ := hB s
      exact ⟨j, fun l h ↦ hj l (Join.right.inj h)⟩)
  obtain ⟨Fσ, w, hFB, hwB, hF₀, hF₁⟩ := exists_cone_extension (fst _ _ ≫ left ≫ f)
    (G₀ ≫ f) (v₀ ≫ f)
    (by
      simp only [← Category.assoc]
      refine congrArg (· ≫ f) ((cancel_mono (rim K (r + 1)).ι).1 ?_)
      ext ⟨⟨d⟩⟩ ⟨σ, s⟩
      exact congrArg (fun Φ : K × Fin (r + 2) ⥤ Join K (Fin (r + 2)) ↦
        (σ.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv s.1)).toFunctor ⋙ Φ :
          ComposableArrows _ d)) (zeroSect_topIncl_foldFirst (K := K) (r := r + 1)))
    (by
      simp only [← Category.assoc]
      refine congrArg (· ≫ f) ((cancel_mono (rim K (r + 1)).ι).1 ?_)
      ext ⟨⟨d⟩⟩ ⟨σ, s⟩
      exact congrArg (fun Φ : K × Fin (r + 2) ⥤ Join K (Fin (r + 2)) ↦
        (σ.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv s.1)).toFunctor ⋙ Φ :
          ComposableArrows _ d)) (oneSect_topIncl_foldFirst (K := K) (r := r + 1)))
    (by
      have e : cylinder K ≫ toRim r =
          lift (𝟙 (nerve K)) (SSet.const (boundaryVertex r 0)) ▷ Δ[1] ≫ G₀ := by
        refine (cancel_mono (rim K (r + 1)).ι).1 ?_
        ext ⟨⟨d⟩⟩ ⟨σ, e⟩
        exact congrArg (fun Φ : (K × Fin 1) × Fin 2 ⥤ Join K (Fin (r + 2)) ↦
          ((σ.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv
            ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K ⟶ Δ[0]).app _ σ))).toFunctor
              ).prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv e)).toFunctor ⋙ Φ :
            ComposableArrows _ d)) (topIncl_foldFirst_inclZero (K := K) (r + 1))
      refine Eq.mp (congrArg₂ IsColimitCocone ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) e).trans (Category.assoc _ _ _))) ?_) hx
      exact congrArg (f.app _) (Subtype.ext (ComposableArrows.ext₀ rfl)))
  -- to the cylinder category
  let m₁ : ((Cyl.miss : (nerve (Cyl K (r + 1))).Subcomplex) : SSet.{max u v}) ⟶ C :=
    Subcomplex.lift (Cyl.miss.ι ≫ nerveMap (Cyl.foldFirst (K := K) (r := r + 1))) (by
      rintro ⟨⟨d⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
      exact foldFirst_mem_rim x hx) ≫ f
  obtain ⟨g₁, hg₁top, hg₁low, hg₁m⟩ := Cyl.exists_extension (unprism K (r + 1) ≫ Fσ)
    (coordMap K (r + 1) ≫ w) Cyl.isClosed_miss m₁
    (by
      ext ⟨⟨d⟩⟩ x
      refine Eq.trans ?_ (Eq.trans (congrArg (fun φ : nerve K ⊗ Δ[r + 1] ⟶ C ↦ φ.app (op ⦋d⦌)
        ((x ⋙ CategoryTheory.Prod.fst _ _ : ComposableArrows K d),
          stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
            (x ⋙ CategoryTheory.Prod.snd _ _).toOrderHom))) hF₁)
        (congrArg (w.app _) (stdSimplex.ext _ _ fun _ ↦ rfl)))
      refine congrArg (Fσ.app _) (Prod.ext rfl ?_)
      exact stdSimplex.ext _ _ fun _ ↦ rfl)
    (fun d P h ↦ by
      obtain ⟨i, hi⟩ := h
      let y := (unprism K (r + 1)).app (op ⦋d⦌) P
      have hs : y.1.2 ∈ B.obj (op ⦋d⦌) := fun hsurj ↦ by
        obtain ⟨l, hl⟩ := hsurj i
        exact hi l ((coord_topObj _).trans hl)
      refine (congrArg (fun φ : (nerve K ⊗ (B : SSet.{max u v})) ⊗ Δ[1] ⟶ C ↦
        φ.app (op ⦋d⦌) ((y.1.1, ⟨y.1.2, hs⟩), y.2)) hFB).trans ?_
      exact congrArg (f.app _) (Subtype.ext rfl))
    (fun ⟨⟨d⟩⟩ x hlow ⟨i, hi⟩ ↦ by
      let s := (coordMap K (r + 1)).app (op ⦋d⦌) x
      have hs : s ∈ B.obj (op ⦋d⦌) := fun hsurj ↦ by
        obtain ⟨l, hl⟩ := hsurj i
        exact hi l hl
      refine (congrArg (fun φ : (B : SSet.{max u v}) ⟶ C ↦ φ.app _ ⟨s, hs⟩) hwB).trans ?_
      exact congrArg (f.app _) (Subtype.ext (comp_foldFirst_eq x hlow).symm))
  let m₂ : ((Cyl.missLow : (nerve (Cyl K (r + 1))).Subcomplex) : SSet.{max u v}) ⟶ C :=
    Subcomplex.lift (Cyl.missLow.ι ≫ nerveMap (Cyl.foldBoth (K := K) (r := r + 1))) (by
      rintro ⟨⟨d⟩⟩ _ ⟨⟨x, i, hi⟩, rfl⟩
      refine ⟨i, fun l ↦ ?_⟩
      have h := hi l
      change Cyl.foldBoth.obj (x.obj l) ≠ _
      generalize x.obj l = z at h
      rcases z with a | a | a
      · exact nofun
      · exact nofun
      · exact fun e ↦ h nofun (Join.right.inj e)) ≫ f
  obtain ⟨g₂, hg₂top, -, hg₂m⟩ := Cyl.exists_extension
    (nerveMap (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _) ≫ left ≫ f)
    (nerveMap (Cyl.lower (K := K) (r := r + 1)) ≫ g₁) Cyl.isClosed_missLow m₂
    (by
      ext ⟨⟨d⟩⟩ x
      let σ : ComposableArrows K d := x ⋙ CategoryTheory.Prod.fst _ _
      have e₁ : ((x ⋙ Cyl.oneSect ⋙ Cyl.topIncl) ⋙ Cyl.lower : ComposableArrows _ d) =
          (x ⋙ zeroSect) ⋙ Cyl.topIncl :=
        congrArg (x ⋙ ·) (oneSect_topIncl_lower (K := K) (r := r + 1))
      refine Eq.trans ?_ ((congrArg (fun φ ↦ φ.app (op ⦋d⦌) (x ⋙ zeroSect :
        ComposableArrows _ d)) hg₁top).symm.trans (congrArg (g₁.app _) e₁.symm))
      refine Eq.trans ?_ ((congrArg (fun φ : nerve K ⊗ Δ[r + 1] ⟶ C ↦ φ.app (op ⦋d⦌)
        (σ, stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          (x ⋙ CategoryTheory.Prod.snd _ _).toOrderHom))) hF₀).symm.trans (congrArg (Fσ.app _)
          (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))))
      rfl)
    (fun d P h ↦ congrArg (f.app _) (Subtype.ext
      (congrArg (P ⋙ ·) (topIncl_foldBoth (K := K) (r := r + 1))).symm))
    (fun ⟨⟨d⟩⟩ x hlow ⟨i, hi⟩ ↦ by
      have hmiss : (x ⋙ Cyl.lower : ComposableArrows _ d) ∈
          (Cyl.miss : (nerve (Cyl K (r + 1))).Subcomplex).obj (op ⦋d⦌) := ⟨i, fun l ↦ by
        refine fun e ↦ hi l (hlow l) (Eq.trans ?_ e)
        change _ = (Cyl.coord (K := K) (r := r + 1)).obj
          ((Cyl.lower (K := K) (r := r + 1)).obj (x.obj l))
        rcases x.obj l with a | a | a <;> rfl⟩
      refine (congrArg (fun φ ↦ φ.app (op ⦋d⦌) ⟨_, hmiss⟩) hg₁m).trans ?_
      exact congrArg (f.app _) (Subtype.ext
        (congrArg (x ⋙ ·) (Cyl.lower_foldFirst (K := K) (r := r + 1)))))
  refine ⟨nerveMap (Cyl.ofJoin (K := K) (r := r + 1)) ≫ g₂, ?_⟩
  ext ⟨⟨d⟩⟩ ⟨x, l, hl⟩
  have h : (x ⋙ Cyl.ofJoin : ComposableArrows _ d) ∈
      (Cyl.missLow : (nerve (Cyl K (r + 1))).Subcomplex).obj (op ⦋d⦌) := ⟨l, fun i hi e ↦ by
    have hl := hl i
    change ∀ k j, (Cyl.ofJoin (K := K) (r := r + 1)).obj (x.obj i) ≠ CylObj.zero k j at hi
    change (Cyl.coord (K := K) (r := r + 1)).obj
      ((Cyl.ofJoin (K := K) (r := r + 1)).obj (x.obj i)) = _ at e
    generalize x.obj i = z at hi e hl
    rcases z with a | j
    · exact hi a 0 rfl
    · exact hl (congrArg Join.right e)⟩
  refine (congrArg (fun φ ↦ φ.app (op ⦋d⦌) ⟨_, h⟩) hg₂m).trans ?_
  exact congrArg (f.app _) (Subtype.ext
    (congrArg (x ⋙ ·) (Cyl.ofJoin_foldBoth (K := K) (r := r + 1))))

/-- **A cone whose cocone is a colimit cocone is a colimit cone over the point.** -/
theorem isColimitOver_of_isColimitCocone {C T : SSet.{max u v}} [Quasicategory C]
    (hT : IsTerminal T) (p : C ⟶ T) {F : nerve (Join K (Fin 1)) ⟶ C}
    (hF : IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0))) :
    IsColimitOver p F := by
  intro r f w _ hf
  subst hf
  obtain ⟨G, hG⟩ := exists_extension_of_isColimitCocone f hF
  exact ⟨G, hG, hT.hom_ext _ _⟩

/-- The cylinder category over one value goes to the join. -/
def toJoin : 𝟭 (Cyl K 0) ⟶ Cyl.foldFirst (K := K) (r := 0) ⋙ Cyl.ofJoin where
  app
    | .zero k i => InducedCategory.homMk
        (𝟙 (Join.left k), homOfLE (Subsingleton.elim (α := Fin 1) i 0).le, 𝟙 _)
    | .one k _ => InducedCategory.homMk (Join.edge k 0, 𝟙 _, homOfLE (Fin.le_last _))
    | .bot _ => 𝟙 _
  naturality := by
    rintro (a | a | a) (b | b | b) g
    all_goals first
      | exact absurd (leOfHom g.hom.2.2) (show ¬ ((1 : Fin 3) ≤ 0) by decide)
      | exact (Join.false_of_right_to_left g.hom.1).elim
      | exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
          (Subsingleton.elim (α := Join.left a ⟶ Join.right (0 : Fin 1)) _ _) (Cyl.snd_eq _ _))
      | exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Cyl.snd_eq _ _))

variable (K) in
/-- The object of the prism over `k` at the level `0` and the one value. -/
abbrev baseSect : K ⥤ (K × Fin (0 + 1)) × Fin 2 :=
  (𝟭 K).prod' ((Functor.const _).obj 0) ⋙ zeroSect (K := K) (r := 0)

/-- The base of the join in the cylinder category. -/
theorem inclLeft_ofJoin : Join.inclLeft K (Fin (0 + 1)) ⋙ Cyl.ofJoin (K := K) (r := 0) =
    baseSect K ⋙ Cyl.topIncl :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- The homotopy to the join is constant on the base. -/
theorem baseSect_toJoin :
    (𝟭 (Fin 2)).prod (baseSect K) ⋙
        transformationFunctor
          (Functor.whiskerLeft (Cyl.topIncl (K := K) (r := 0)) (toJoin (K := K))) =
      CategoryTheory.Prod.snd (Fin 2) K ⋙ baseSect K ⋙ Cyl.topIncl := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨e, k⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨e, k⟩ ⟨e', k'⟩ ⟨h, g⟩
    match e, e' with
    | 0, 0 => exact heq_of_eq (InducedCategory.hom_ext
        (CategoryTheory.Prod.hom_ext (Category.id_comp _) (Cyl.snd_eq _ _)))
    | 0, 1 =>
      refine heq_of_eq (InducedCategory.hom_ext
        (CategoryTheory.Prod.hom_ext ?_ (Cyl.snd_eq _ _)))
      exact Category.id_comp _
    | 1, 0 => exact absurd (leOfHom h) (show ¬ ((1 : Fin 2) ≤ 0) by decide)
    | 1, 1 => exact heq_of_eq (InducedCategory.hom_ext
        (CategoryTheory.Prod.hom_ext (Category.id_comp _) (Cyl.snd_eq _ _)))

/-- **Every cocone comes from a cone**, which is a colimit cocone after the maps after which the
cocone is one. -/
theorem exists_cone {C : SSet.{max u v}} [Quasicategory C] (h : nerve K ⊗ Δ[1] ⟶ C)
    (x : C _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ C, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = ι₀ ≫ h ∧
      F.app _ (rightVertex K 0 0) = x ∧
      ∀ {Y : SSet.{max u v}} [Quasicategory Y] (f : C ⟶ Y),
        IsColimitCocone (h ≫ f) (f.app _ x) →
          IsColimitCocone (cylinder K ≫ F ≫ f) (f.app _ x) := by
  obtain ⟨g, hgtop, hglow, -⟩ := Cyl.exists_extension (M := (⊥ : (nerve (Cyl K 0)).Subcomplex))
    (unprism K 0 ≫ fst _ _ ▷ Δ[1] ≫ h) (SSet.const x) (fun _ _ _ _ _ _ _ _ h ↦ h.elim)
    { app := fun _ ↦ ↾fun y ↦ y.2.elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ y.2.elim }
    (by
      ext ⟨⟨d⟩⟩ y
      refine Eq.trans ?_ (congrArg (fun φ : nerve K ⟶ C ↦ φ.app (op ⦋d⦌)
        (y ⋙ CategoryTheory.Prod.fst _ _)) hx)
      exact congrArg (h.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl)))
    (fun _ _ h ↦ h.elim) (fun _ _ _ h ↦ h.elim)
  refine ⟨nerveMap (Cyl.ofJoin (K := K) (r := 0)) ≫ g, ?_, ?_, fun {Y} _ f hf ↦ ?_⟩
  · ext ⟨⟨d⟩⟩ σ
    refine (congrArg (g.app (op ⦋d⦌)) (congrArg (fun Φ : K ⥤ Cyl K 0 ↦
      (σ ⋙ Φ : ComposableArrows _ d)) inclLeft_ofJoin)).trans ?_
    refine (congrArg (fun φ ↦ φ.app (op ⦋d⦌) (σ ⋙ baseSect K : ComposableArrows _ d))
      hgtop).trans ?_
    exact congrArg (h.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
  · refine (hglow _ _ fun l k i e ↦ absurd e
      (show (CylObj.bot 0 : CylObj K 0) ≠ CylObj.zero k i from nofun)).trans ?_
    exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map θ.op x) (Subsingleton.elim _ _)).trans
      (C.map_id_apply _ x)
  · let c : nerve K ⊗ Δ[1] ⟶ nerve ((K × Fin (0 + 1)) × Fin 2) :=
      lift (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (snd _ _) ≫ prism K 0
    let τ := Functor.whiskerLeft (Cyl.topIncl (K := K) (r := 0)) (toJoin (K := K))
    let S : (nerve K ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y := c ▷ Δ[1] ≫ nerveHomotopy τ ≫ g ≫ f
    have hS₀ : ι₀ ≫ S = h ≫ f := by
      refine (ι₀_comp_assoc c _).trans ?_
      rw [ι₀_nerveHomotopy_assoc]
      show c ≫ nerveMap (Cyl.topIncl (K := K) (r := 0)) ≫ g ≫ f = _
      rw [reassoc_of% hgtop]
      refine Eq.trans ?_ (Category.id_comp _)
      simp only [c, Category.assoc]
      rw [reassoc_of% (prism_unprism K 0)]
      simp only [← Category.assoc]
      congr 2
    have hS₁ : ι₁ ≫ S = cylinder K ≫ (nerveMap Cyl.ofJoin ≫ g) ≫ f := by
      refine (ι₁_comp_assoc c _).trans ?_
      rw [ι₁_nerveHomotopy_assoc]
      rfl
    let L : SSet.Homotopy (h ≫ f) (cylinder K ≫ (nerveMap Cyl.ofJoin ≫ g) ≫ f) :=
      SSet.Homotopy.ofCylinder S hS₀ hS₁
    let a : Edge (f.app _ x) (f.app _ x) := Edge.id _
    have ha : IsEquivalenceEdge_o a := ⟨Edge.InvStruct.invStructId _⟩
    have hstart : ι₀ ▷ Δ[1] ≫ S = fst _ _ ≫ ι₀ ≫ h ≫ f := by
      ext ⟨⟨d⟩⟩ ⟨σ, e⟩
      refine congrArg (f.app _) ?_
      refine (congrArg (g.app _) (congrArg (fun Φ : Fin 2 × K ⥤ Cyl K 0 ↦
        ((SimplexCategory.toCat.map (stdSimplex.objEquiv e)).toFunctor.prod' σ ⋙ Φ :
          ComposableArrows _ d)) baseSect_toJoin)).trans ?_
      refine (congrArg (fun φ ↦ φ.app (op ⦋d⦌) (σ ⋙ baseSect K : ComposableArrows _ d))
        hgtop).trans ?_
      exact congrArg (h.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
    have hend : ι₁ ▷ Δ[1] ≫ S = snd _ _ ≫ SSet.yonedaEquiv.symm a.edge := by
      ext ⟨⟨d⟩⟩ ⟨σ, e⟩
      refine (congrArg (f.app _) (hglow _ _ fun l k i ↦ ?_)).trans ?_
      · change (transformationFunctor τ).obj
          (stdSimplex.asOrderHom e l, ((σ.obj l, (0 : Fin 1)), (1 : Fin 2))) ≠ _
        generalize stdSimplex.asOrderHom e l = j
        match j with
        | 0 => exact nofun
        | 1 => exact nofun
      · refine (NatTrans.naturality_apply f _ x).trans ?_
        show Y.map _ (f.app _ x) = Y.map _ (Y.map _ (f.app _ x))
        rw [← Y.map_comp_apply]
        exact congrArg (fun θ ↦ Y.map θ (f.app _ x)) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    exact isColimitCocone_iff_isColimitCylinder.2 ((SSet.IsColimitCylinder.iff_of_homotopy L
      (SSet.Homotopy.isInvertible_of_ends L ha hstart hend) a ha hend).1
        (isColimitCocone_iff_isColimitCylinder.1 hf))

end InfinityCat.NerveCone
