import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.EdgeSquarePasting
import Canon.Lemmas.ComplementaryLemmas.InftyCat.NCatTower
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts

/-!
# Discrete spaces and their points

In the ∞-category of spaces, let `f : S ⟶ *` be the projection of a discrete space.  The diagonal of
`f` is a monomorphism: its own diagonal is an equivalence, for every choice of kernel pairs.  The
edges `* ⟶ S` are the elements of the set `S`, each of them is a section of `f`, and the fibre
product of two different ones is empty.

## Main results

* `ComplementaryLemmas.nonempty_invStruct_diag`: the diagonal of a pullback of a monomorphism.
* `ComplementaryLemmas.DiscreteSpaces.nonempty_invStruct_diag_diag`: the diagonal of a discrete space is a
  monomorphism.
* `ComplementaryLemmas.DiscreteSpaces.nonempty_equiv_points`: the points of a discrete space.
* `ComplementaryLemmas.DiscreteSpaces.isEmpty_of_points`: the fibre product of two different points.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open FoundationalLemmas.SigmaInfinity
open InfinityCat.SpacesProduct (edgeOfHom edgeOfHom_id exists_edgeOfHom_eq exists_vertexOf_eq
  homotopyHom_edgeOfHom_comp)

namespace ComplementaryLemmas

section

variable {X : SSet.{u}} [Quasicategory X]

/-- A section of an equivalence is an equivalence. -/
theorem nonempty_invStruct_of_section {x y : X _⦋0⦌} {δ : SSet.Edge x y} {π : SSet.Edge y x}
    (d : SSet.Edge.CompStruct δ π (.id x)) (hπ : Nonempty π.InvStruct) : Nonempty δ.InvStruct := by
  obtain ⟨I⟩ := hπ
  have := isIso_homMk_of_invStruct I
  refine nonempty_invStruct_of_isIso_homMk δ ?_
  have hd := (Truncated.HomotopyCategory.homMk_comp_homMk d.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  rw [← IsIso.eq_comp_inv, Category.id_comp] at hd
  rw [hd]
  infer_instance

/-- **The diagonal of a pullback of a monomorphism is an equivalence.**  Let `f` have a kernel pair
whose first projection is an equivalence.  Then every kernel pair of a pullback `f'` of `f` has a
diagonal that is an equivalence. -/
theorem nonempty_invStruct_diag {x' y' x y p : X _⦋0⦌} {f' : SSet.Edge x' y'} {f : SSet.Edge x y}
    {u : SSet.Edge x' x} {v : SSet.Edge y' y} {S : EdgeSquare f' f u v}
    (hS : IsPullbackSquare S.lower S.upper) {π₁ π₂ : SSet.Edge p x} {h : SSet.Edge p y}
    {τ₁ : SSet.Edge.CompStruct π₁ f h} {τ₂ : SSet.Edge.CompStruct π₂ f h}
    (hp : IsPullbackSquare τ₁ τ₂) (hπ : Nonempty π₁.InvStruct) (K : KernelPair f') :
    Nonempty K.diag.InvStruct := by
  obtain ⟨δ, d₁, d₂, k, t₁, t₂, h₁, h₂⟩ := exists_diagonal hp
  obtain ⟨w, P₁, P₂, H, D, I₁, I₂, -, -, -, -, -, -, hD⟩ := exists_kernelPairMap S K
    ⟨p, π₁, π₂, h, τ₁, τ₂, hp, δ, d₁, d₂, k, ⟨t₁, h₁⟩, t₂, h₂⟩
  exact nonempty_invStruct_of_isPullbackSquare (hD hS).2 (nonempty_invStruct_of_section d₁ hπ)

end

namespace DiscreteSpaces

attribute [local instance] quasicategory_infinityCategoryOfSpaces
attribute [local instance 2000] Preorder.smallCategory

/-- The edge of an identity map is an identity edge. -/
theorem edgeOfHom_id_eq (X : InfinityCat.Kan.{u}) : edgeOfHom (𝟙 X) = .id _ :=
  SSet.Edge.ext (edgeOfHom_id X)

/-- A triangle of spaces is strictly commutative after a map to a discrete space. -/
theorem comp_eq_of_compStruct {X Y Z : InfinityCat.Kan.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (τ : SSet.Edge.CompStruct (edgeOfHom a) (edgeOfHom b) (edgeOfHom c)) {S : Type u}
    (g : Z.obj ⟶ HigherCat.discrete.obj S) : a.hom ≫ b.hom ≫ g = c.hom ≫ g := by
  have h := (homotopyHom_edgeOfHom_comp a b).symm.trans
    (Truncated.HomotopyCategory.homMk_comp_homMk τ.toTruncated)
  obtain ⟨H⟩ := (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff (a ≫ b) c).1 h
  exact (Category.assoc _ _ _).symm.trans (HigherCat.eq_of_homotopy_discrete
    (HigherCat.homotopyPostcomp H g))

/-- A cartesian square of Kan complexes with Kan fibrations into the last corner is a pullback
square of the edges of its maps. -/
theorem exists_isPullbackSquare_edgeOfHom {P A A' B : InfinityCat.Kan.{u}} {p : P ⟶ A} {q : P ⟶ A'}
    {f : A ⟶ B} {g : A' ⟶ B} (h : IsPullback p.hom q.hom f.hom g.hom) (hf : Fibration f.hom)
    (hg : Fibration g.hom) :
    ∃ S : EdgeSquare (edgeOfHom q) (edgeOfHom f) (edgeOfHom p) (edgeOfHom g),
      IsPullbackSquare S.lower S.upper := by
  let S := squareOfMaps p q f g (ObjectProperty.hom_ext _ h.w.symm)
  have hS : IsFibrantPullback S :=
    { isPullback := by
        simp only [FoundationalLemmas.SigmaInfinity.cornerMap, S, squareOfMaps_top,
          squareOfMaps_left, squareOfMaps_right, squareOfMaps_bottom]
        exact h
      fibration_right := by
        simp only [FoundationalLemmas.SigmaInfinity.cornerMap, S, squareOfMaps_right]
        exact hf
      fibration_bottom := by
        simp only [FoundationalLemmas.SigmaInfinity.cornerMap, S, squareOfMaps_bottom]
        exact hg }
  have key : ∀ {a b : Fin 2 × Fin 2} (h₁ : a.1 ≤ b.1) (h₂ : a.2 ≤ b.2) {m : S.obj a ⟶ S.obj b}
      (_ : S.map (homOfLE (⟨h₁, h₂⟩ : a ≤ b)) = m),
      (CoherentNerve.strictSquare S).app _ (unitSquareEdge a.1 a.2 b.1 b.2 h₁ h₂).edge =
        (edgeOfHom m).edge := by
    rintro a b h₁ h₂ _ rfl
    refine congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ?_)
    exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  obtain ⟨T, hT⟩ := exists_edgeSquare (f' := edgeOfHom q) (f := edgeOfHom f) (u := edgeOfHom p)
    (v := edgeOfHom g) (CoherentNerve.strictSquare S)
    (key (a := (0, 0)) (b := (0, 1)) (by decide) (by decide) (squareOfMaps_left ..))
    (key (a := (1, 0)) (b := (1, 1)) (by decide) (by decide) (squareOfMaps_right ..))
    (key (a := (0, 0)) (b := (1, 0)) (by decide) (by decide) (squareOfMaps_top ..))
    (key (a := (0, 1)) (b := (1, 1)) (by decide) (by decide) (squareOfMaps_bottom ..))
  exact ⟨T, hT.isPullbackSquare_iff.2 (isPullbackSquare_strictSquare hS)⟩

/-- Maps between discrete simplicial sets are Kan fibrations. -/
theorem fibration_of_discrete {X Y : SSet.{u}} {S T : Type u} (e : X ≅ HigherCat.discrete.obj S)
    (e' : Y ≅ HigherCat.discrete.obj T) (g : X ⟶ Y) : Fibration g := by
  have h : e.inv ≫ g ≫ e'.hom = HigherCat.discrete.map ((e.inv ≫ g ≫ e'.hom).app (op ⦋0⦌)) := by
    ext n x
    exact (HigherCat.discrete_app_map (e.inv ≫ g ≫ e'.hom)
      (SimplexCategory.const ⦋0⦌ n.unop 0).op x).symm
  have := HigherCat.fibration_discrete_map ((e.inv ≫ g ≫ e'.hom).app (op ⦋0⦌))
  rw [← h, HomotopicalAlgebra.fibration_iff] at this
  rw [HomotopicalAlgebra.fibration_iff]
  exact (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk e e' (by simp))).2 this

/-- The kernel pair of a map from a discrete simplicial set to a point consists of the pairs. -/
theorem isPullback_discrete (S : Type u) {A B : SSet.{u}} (e : A ≅ HigherCat.discrete.obj S)
    (hB : IsTerminal B) (f : A ⟶ B) :
    IsPullback (HigherCat.discrete.map (↾(Prod.fst : S × S → S)) ≫ e.inv)
      (HigherCat.discrete.map (↾(Prod.snd : S × S → S)) ≫ e.inv) f f := by
  have h := (IsPullback.of_is_product (Types.binaryProductLimit S S) Types.isTerminalPUnit).map
    HigherCat.discrete.{u}
  refine h.of_iso (Iso.refl _) e.symm e.symm
    ((Types.isTerminalPUnit.isTerminalObj HigherCat.discrete _).uniqueUpToIso hB) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact hB.hom_ext _ _
  · exact hB.hom_ext _ _

/-- **The diagonal of a discrete space is a monomorphism.**  For the projection `f` of a discrete
space to a point, every kernel pair `K` of `f` and every kernel pair of the diagonal of `K`, the
second diagonal is an equivalence. -/
theorem nonempty_invStruct_diag_diag {A B : InfinityCat.Kan.{u}} {S : Type u}
    (e : A.obj ≅ HigherCat.discrete.obj S) (hB : IsTerminal B.obj) (f : A ⟶ B)
    (K : KernelPair (edgeOfHom f)) (L : KernelPair K.diag) : Nonempty L.diag.InvStruct := by
  let P : InfinityCat.Kan.{u} := ⟨HigherCat.discrete.obj (S × S), HigherCat.discrete_kanComplex _⟩
  let p : P ⟶ A := ObjectProperty.homMk (HigherCat.discrete.map (↾(Prod.fst : S × S → S)) ≫ e.inv)
  let q : P ⟶ A := ObjectProperty.homMk (HigherCat.discrete.map (↾(Prod.snd : S × S → S)) ≫ e.inv)
  let t : B.obj ≅ HigherCat.discrete.obj PUnit :=
    hB.uniqueUpToIso (Types.isTerminalPUnit.isTerminalObj HigherCat.discrete _)
  have hf := fibration_of_discrete e t f.hom
  obtain ⟨Q, hQ⟩ := exists_isPullbackSquare_edgeOfHom (p := p) (q := q) (f := f) (g := f)
    (isPullback_discrete S e hB f.hom) hf hf
  obtain ⟨δ, d₁, d₂, k, t₁, t₂, h₁, h₂⟩ := exists_diagonal hQ
  obtain ⟨δ, rfl⟩ := exists_edgeOfHom_eq δ
  have hδ : δ.hom ≫ q.hom = 𝟙 A.obj := by
    rw [← cancel_mono e.hom, Category.assoc]
    exact comp_eq_of_compStruct (c := 𝟙 A) (edgeOfHom_id_eq A ▸ d₁) e.hom
  have : Mono δ.hom := mono_of_mono_fac hδ
  have hδ' := fibration_of_discrete e (Iso.refl _) δ.hom
  obtain ⟨R, hR⟩ := exists_isPullbackSquare_edgeOfHom (p := 𝟙 A) (q := 𝟙 A) (f := δ) (g := δ)
    (IsKernelPair.id_of_mono δ.hom) hδ' hδ'
  obtain ⟨w, P₁, P₂, H, D, I₁, I₂, -, -, -, -, -, -, hD⟩ :=
    exists_kernelPairMap (EdgeSquare.const (edgeOfHom f)) K
      ⟨_, _, _, _, Q.lower, Q.upper, hQ, _, d₁, d₂, k, ⟨t₁, h₁⟩, t₂, h₂⟩
  refine nonempty_invStruct_diag (hD (EdgeSquare.isPullbackSquare_const _)).2 hR ?_ L
  rw [edgeOfHom_id_eq]
  exact ⟨.invStructId _⟩

variable {s t : kanComplexNerve.{u} _⦋0⦌}

/-- Every edge from a point to a space is a section of every edge from the space to the point. -/
theorem nonempty_section (ht : IsTerminal (InfinityCat.vertexKan t).obj) (i : SSet.Edge t s)
    (f : SSet.Edge s t) : Nonempty (SSet.Edge.CompStruct i f (.id t)) := by
  obtain ⟨A, rfl⟩ := exists_vertexOf_eq s
  obtain ⟨B, rfl⟩ := exists_vertexOf_eq t
  obtain ⟨i, rfl⟩ := exists_edgeOfHom_eq i
  obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq f
  refine (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2
    ((homotopyHom_edgeOfHom_comp i f).trans ?_)
  rw [← edgeOfHom_id_eq]
  exact congrArg (fun g => InfinityCat.homotopyHom (edgeOfHom g))
    (ObjectProperty.hom_ext _ (ht.hom_ext _ _))

/-- **The edges from a point to the discrete space on a set are the elements of the set.** -/
theorem nonempty_equiv_points {S : Type u}
    (e : (InfinityCat.vertexKan s).obj ≅ HigherCat.discrete.obj S)
    (ht : IsTerminal (InfinityCat.vertexKan t).obj) : Nonempty (S ≃ SSet.Edge t s) := by
  obtain ⟨A, rfl⟩ := exists_vertexOf_eq s
  obtain ⟨B, rfl⟩ := exists_vertexOf_eq t
  let k : HigherCat.discrete.obj PUnit ≅ B.obj :=
    (Types.isTerminalPUnit.isTerminalObj HigherCat.discrete _).uniqueUpToIso ht
  let p (x : S) : B ⟶ A :=
    ObjectProperty.homMk (k.inv ≫ HigherCat.discrete.map (↾fun _ => x) ≫ e.inv)
  have hp (x : S) : k.hom ≫ (p x).hom ≫ e.hom = HigherCat.discrete.map (↾fun _ => x) := by
    change k.hom ≫ (k.inv ≫ _ ≫ e.inv) ≫ e.hom = _
    simp
  refine ⟨.ofBijective (fun x => edgeOfHom (p x)) ⟨fun x y h => ?_, fun i => ?_⟩⟩
  · obtain ⟨H⟩ := (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff (p x) (p y)).1
      (congrArg InfinityCat.homotopyHom h)
    have h' := (hp x).symm.trans ((congrArg (k.hom ≫ ·) (HigherCat.eq_of_homotopy_discrete
      (HigherCat.homotopyPostcomp H e.hom))).trans (hp y))
    exact congrArg (fun g => g.app (op ⦋0⦌) PUnit.unit) h'
  · obtain ⟨i, rfl⟩ := exists_edgeOfHom_eq i
    refine ⟨(k.hom ≫ i.hom ≫ e.hom).app (op ⦋0⦌) PUnit.unit, congrArg edgeOfHom ?_⟩
    refine ObjectProperty.hom_ext _ ((cancel_epi k.hom).1 ((cancel_mono e.hom).1 ?_))
    refine (Category.assoc _ _ _).trans ((hp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    ext n x
    exact HigherCat.discrete_app_map (k.hom ≫ i.hom ≫ e.hom)
      (SimplexCategory.const ⦋0⦌ n.unop 0).op x

/-- **Two different points of a discrete space have an empty fibre product**: a space `o` with maps
to the point over both of them has no vertex. -/
theorem isEmpty_of_points {S : Type u}
    (e : (InfinityCat.vertexKan s).obj ≅ HigherCat.discrete.obj S)
    (ht : IsTerminal (InfinityCat.vertexKan t).obj) {i j : SSet.Edge t s} (hij : i ≠ j)
    {o : kanComplexNerve.{u} _⦋0⦌} {a b : SSet.Edge o t} {h : SSet.Edge o s}
    (τ : SSet.Edge.CompStruct a i h) (τ' : SSet.Edge.CompStruct b j h) :
    IsEmpty ((InfinityCat.vertexKan o).obj _⦋0⦌) := by
  obtain ⟨A, rfl⟩ := exists_vertexOf_eq s
  obtain ⟨B, rfl⟩ := exists_vertexOf_eq t
  obtain ⟨O, rfl⟩ := exists_vertexOf_eq o
  obtain ⟨i, rfl⟩ := exists_edgeOfHom_eq i
  obtain ⟨j, rfl⟩ := exists_edgeOfHom_eq j
  obtain ⟨a, rfl⟩ := exists_edgeOfHom_eq a
  obtain ⟨b, rfl⟩ := exists_edgeOfHom_eq b
  obtain ⟨h, rfl⟩ := exists_edgeOfHom_eq h
  refine ⟨fun v => hij (congrArg edgeOfHom ?_)⟩
  have hab : a.hom = b.hom := ht.hom_ext _ _
  have key : a.hom ≫ i.hom = a.hom ≫ j.hom := by
    refine (cancel_mono e.hom).1 ((Category.assoc _ _ _).trans
      ((comp_eq_of_compStruct τ e.hom).trans ((comp_eq_of_compStruct τ' e.hom).symm.trans ?_)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun g => (g ≫ j.hom) ≫ e.hom) hab.symm)
  have : IsIso (SSet.yonedaEquiv.symm v ≫ a.hom) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ ht _
  refine ObjectProperty.hom_ext _ ((cancel_epi (SSet.yonedaEquiv.symm v ≫ a.hom)).1 ?_)
  exact (Category.assoc _ _ _).trans ((congrArg _ key).trans (Category.assoc _ _ _).symm)

end DiscreteSpaces

end ComplementaryLemmas
