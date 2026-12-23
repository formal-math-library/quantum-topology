import Canon.AlgebraicTopology.SimplicialCategory.Homotopy
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SimplicialCategory

/-- An `SSet.Homotopy` into `nerve (Fin 2)` goes up at every vertex. -/
theorem SSet.Homotopy.obj_le_of_nerve {K : SSet.{0}} {f g : K ⟶ nerve (Fin 2)}
    (H : SSet.Homotopy f g) (x : K _⦋0⦌) : (f.app _ x).obj 0 ≤ (g.app _ x).obj 0 := by
  let H' := H.toSimplicialObjectHomotopy
  have h₁ := ConcreteCategory.congr_hom (H'.h_last_comp_δ_last 0) x
  have h₀ := ConcreteCategory.congr_hom (H'.h_zero_comp_δ_zero 0) x
  rw [CategoryTheory.comp_apply, show Fin.last 0 = (0 : Fin 1) from rfl] at h₁
  rw [CategoryTheory.comp_apply] at h₀
  generalize H'.h 0 x = w at h₁ h₀
  have e₁ := congrArg (fun s : ComposableArrows (Fin 2) 0 => s.obj 0) h₁
  have e₀ := congrArg (fun s : ComposableArrows (Fin 2) 0 => s.obj 0) h₀
  have hw : w.obj 0 ≤ w.obj 1 := leOfHom (w.map (homOfLE (by decide)))
  exact e₁.symm.trans_le (le_of_le_of_eq hw e₀)

namespace SSet.SimplicialHomotopy

/-- The vertex `ε` of `nerve (Fin 2)`. -/
abbrev finVertex (ε : Fin 2) : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ ε

/-- Degenerate case: every simplicial object is simplicially homotopic to itself. -/
theorem nonempty_refl {C : SSet.{0}} [SSet.Quasicategory C]
    (X : nerve (AsSmall.{0} SimplexCategoryᵒᵖ) ⟶ C) : Nonempty (SimplicialHomotopy X X) :=
  ⟨RelativeMorphism.Homotopy.refl _⟩

/-- Direction: there is no simplicial homotopy from the constant simplicial object at `1` to the
constant one at `0` in `N(Fin 2)` (there is no edge `1 → 0`). -/
theorem isEmpty_const_one_zero :
    IsEmpty (SimplicialHomotopy (C := nerve (Fin 2)) (SSet.const (finVertex 1))
      (SSet.const (finVertex 0))) := by
  refine ⟨fun H => ?_⟩
  have h := SSet.Homotopy.obj_le_of_nerve H
    (ComposableArrows.mk₀ (AsSmall.up.obj (op (Over.mk (𝟙 ⦋1⦌)))))
  exact absurd h (by decide : ¬ ((1 : Fin 2) ≤ 0))

/-- Agreement: `iε* δ* = id`, so both ends of a simplicial homotopy `X ⇒ Y` are maps `X → Y`. -/
theorem vertexRestrict_comp_sliceForget (ε : Fin 2) :
    SSet.vertexRestrict.{0} ε ≫ SSet.sliceForget = 𝟙 _ := rfl

/-- `iε` sends the vertex `[0]` of `N(Δ)ᵒᵖ` to `[0] → {ε} ⊆ [1]` (tests `ε`). -/
theorem vertexRestrict_vertex (ε : Fin 2) :
    (AsSmall.down.obj (((SSet.vertexRestrict.{0} ε).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋0⦌)))).obj 0)).unop.hom.toOrderHom 0 = ε :=
  rfl

/-- Agreement: a simplicial homotopy `X ⇒ Y` exists iff a homotopy `X → Y` of `Fun(N(Δ)ᵒᵖ, C)`
does: `restrict` one way, precomposition with `δ*` the other. -/
theorem nonempty_iff {C : SSet.{0}} [SSet.Quasicategory C]
    (X Y : nerve (AsSmall.{0} SimplexCategoryᵒᵖ) ⟶ C) :
    Nonempty (SimplicialHomotopy X Y) ↔ Nonempty (SSet.Homotopy X Y) :=
  ⟨fun ⟨h⟩ => ⟨h.restrict 0⟩, fun ⟨H⟩ => ⟨RelativeMorphism.Homotopy.precomp H
    (RelativeMorphism.botEquiv.symm SSet.sliceForget) (Subcomplex.isInitialBot.hom_ext _ _)⟩⟩

end SSet.SimplicialHomotopy

namespace CategoryTheory.SimplicialCategory.HomotopyEquiv

/-- Degenerate case: an isomorphism is a simplicial homotopy equivalence (constant homotopies). -/
noncomputable def ofIso {M : Type*} [Category M] [SimplicialCategory M] {m n : M} (i : m ≅ n) :
    HomotopyEquiv m n where
  hom := i.hom
  inv := i.inv
  homInvHomotopy := by rw [i.hom_inv_id]; exact SSet.Edge.id _
  invHomHomotopy := by rw [i.inv_hom_id]; exact SSet.Edge.id _

/-- Direction: `Δ[1] → Δ[0]` with homotopy inverse the vertex `1` is not a simplicial homotopy
equivalence: a homotopy `gf ⇒ 1` would be an order map `[1] × [1] → [1]` with
`h(0, 0) = 1`, `h(0, 1) = 0`. -/
theorem inv_ne_vertexOne (e : HomotopyEquiv (Δ[1] : SSet.{0}) Δ[0]) :
    e.inv ≠ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  obtain ⟨f, g, E, -⟩ := e
  intro hinv
  dsimp only at hinv
  subst hinv
  let T := Functor.functorHom (Δ[1] : SSet.{0}) Δ[1]
  let z : T.obj (op ⦋1⦌) := E.edge
  let x₀ : (Δ[1] : SSet.{0}) _⦋1⦌ := ULift.up (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  have hs : z.app (op ⦋0⦌) (SimplexCategory.δ 1).op ((Δ[1] : SSet.{0}).δ 1 x₀) =
      (f ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app _
        ((Δ[1] : SSet.{0}).δ 1 x₀) :=
    congrArg (fun y : T.obj (op ⦋0⦌) => y.app (op ⦋0⦌) (𝟙 _) ((Δ[1] : SSet.{0}).δ 1 x₀))
      E.src_eq
  have ht : z.app (op ⦋0⦌) (SimplexCategory.δ 0).op ((Δ[1] : SSet.{0}).δ 0 x₀) =
      (Δ[1] : SSet.{0}).δ 0 x₀ :=
    congrArg (fun y : T.obj (op ⦋0⦌) => y.app (op ⦋0⦌) (𝟙 _) ((Δ[1] : SSet.{0}).δ 0 x₀))
      E.tgt_eq
  have n₁ : z.app (op ⦋0⦌) (SimplexCategory.δ 1).op ((Δ[1] : SSet.{0}).δ 1 x₀) =
      (Δ[1] : SSet.{0}).δ 1 (z.app (op ⦋1⦌) (𝟙 _) x₀) :=
    ConcreteCategory.congr_hom (z.naturality (SimplexCategory.δ 1).op (𝟙 _)) x₀
  have n₀ : z.app (op ⦋0⦌) (SimplexCategory.δ 0).op ((Δ[1] : SSet.{0}).δ 0 x₀) =
      (Δ[1] : SSet.{0}).δ 0 (z.app (op ⦋1⦌) (𝟙 _) x₀) :=
    ConcreteCategory.congr_hom (z.naturality (SimplexCategory.δ 0).op (𝟙 _)) x₀
  have A := n₁.symm.trans hs
  have B := n₀.symm.trans ht
  generalize z.app (op ⦋1⦌) (𝟙 _) x₀ = w at A B
  have a : w.down.toOrderHom 0 = 1 :=
    congrArg (fun y : (Δ[1] : SSet.{0}) _⦋0⦌ => y.down.toOrderHom 0) A
  have b : w.down.toOrderHom 1 = 0 :=
    congrArg (fun y : (Δ[1] : SSet.{0}) _⦋0⦌ => y.down.toOrderHom 0) B
  have hle := w.down.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  rw [a, b] at hle
  exact absurd hle (by decide)

end CategoryTheory.SimplicialCategory.HomotopyEquiv

namespace CategoryTheory.SimplicialObject

/-- The levelwise tensor with the terminal simplicial set: `(K ⊗ ∗)_n ≃ K_n` (not `K_0`). -/
theorem levelwiseTensor_const_punit (K : SSet.{0}) (n : SimplexCategoryᵒᵖ) :
    Nonempty (((levelwiseTensor.obj K).obj ((Functor.const _).obj PUnit.{1})).obj n ≃ K.obj n) :=
  ⟨(Types.coproductIso _).toEquiv.trans (Equiv.sigmaPUnit _)⟩

variable {N : Type*} [Category N] [HasCoproducts.{0} N]

/-- Degenerate case: `(Δ[0] ⊗ X)_n ≅ X_n`, since `Δ[0]` has one simplex in each degree. -/
theorem levelwiseTensor_stdSimplex_zero (X : SimplicialObject N) (n : SimplexCategoryᵒᵖ) :
    Nonempty (((levelwiseTensor.obj Δ[0]).obj X).obj n ≅ X.obj n) := by
  rw [levelwiseTensor_obj_obj_obj]
  have : Unique (Δ[0].obj n) := SSet.stdSimplex.objEquiv.unique
  exact ⟨coproductUniqueIso _⟩

/-- The `d¹` end of a map `φ : Δ[1] ⊗ X ⟶ Y` is its restriction to the summand of the constant
simplex at the vertex `0`. -/
theorem levelwiseTensor_δ_one_ι {X Y : SimplicialObject N}
    (φ : (levelwiseTensor.obj Δ[1]).obj X ⟶ Y) (n : SimplexCategoryᵒᵖ) (k : Δ[0].obj n) :
    Sigma.ι (fun _ : (Δ[0] : SSet.{0}).obj n => X.obj n) k ≫
        ((levelwiseTensor.map (SSet.stdSimplex.δ 1)).app X ≫ φ).app n =
      Sigma.ι (fun _ : (Δ[1] : SSet.{0}).obj n => X.obj n) (SSet.stdSimplex.const 1 0 n) ≫
        φ.app n := by
  have e : (SSet.stdSimplex.δ 1).app n k = SSet.stdSimplex.const 1 0 n := by
    rw [SSet.stdSimplex.δ_one_eq_const]; rfl
  rw [NatTrans.comp_app, levelwiseTensor_map_app_app]
  erw [Sigma.ι_comp_map'_assoc]
  rw [Category.id_comp]
  exact congrArg (fun i => Sigma.ι (fun _ : (Δ[1] : SSet.{0}).obj n => X.obj n) i ≫ φ.app n) e

/-- The `d⁰` end of a map `φ : Δ[1] ⊗ X ⟶ Y` is its restriction to the summand of the constant
simplex at the vertex `1`. -/
theorem levelwiseTensor_δ_zero_ι {X Y : SimplicialObject N}
    (φ : (levelwiseTensor.obj Δ[1]).obj X ⟶ Y) (n : SimplexCategoryᵒᵖ) (k : Δ[0].obj n) :
    Sigma.ι (fun _ : (Δ[0] : SSet.{0}).obj n => X.obj n) k ≫
        ((levelwiseTensor.map (SSet.stdSimplex.δ 0)).app X ≫ φ).app n =
      Sigma.ι (fun _ : (Δ[1] : SSet.{0}).obj n => X.obj n) (SSet.stdSimplex.const 1 1 n) ≫
        φ.app n := by
  have e : (SSet.stdSimplex.δ 0).app n k = SSet.stdSimplex.const 1 1 n := by
    rw [SSet.stdSimplex.δ_zero_eq_const]; rfl
  rw [NatTrans.comp_app, levelwiseTensor_map_app_app]
  erw [Sigma.ι_comp_map'_assoc]
  rw [Category.id_comp]
  exact congrArg (fun i => Sigma.ι (fun _ : (Δ[1] : SSet.{0}).obj n => X.obj n) i ≫ φ.app n) e

end CategoryTheory.SimplicialObject

namespace CategoryTheory.Functor

/-- The pointwise tensor `Δ[1] ⊗ X` (cartesian tensor on `SSet`) has, at each `d` with a vertex,
a 1-simplex whose two vertices differ. -/
theorem pointwiseTensor_stdSimplex_one {D : Type} [Category D] (X : D ⥤ SSet.{0}) (d : D)
    (x : (X.obj d) _⦋0⦌) :
    ∃ e : (((curriedTensor SSet.{0}).pointwiseTensor D).obj Δ[1] |>.obj X |>.obj d) _⦋1⦌,
      (((curriedTensor SSet.{0}).pointwiseTensor D).obj Δ[1] |>.obj X |>.obj d).δ 1 e ≠
        (((curriedTensor SSet.{0}).pointwiseTensor D).obj Δ[1] |>.obj X |>.obj d).δ 0 e := by
  refine ⟨((ULift.up (𝟙 ⦋1⦌) : (Δ[1] : SSet.{0}) _⦋1⦌), (X.obj d).σ 0 x), fun h => ?_⟩
  have := congrArg (fun p : (Δ[1] : SSet.{0}) _⦋0⦌ × (X.obj d) _⦋0⦌ => p.1.down.toOrderHom 0) h
  exact absurd this (by decide : ¬ ((0 : Fin 2) = 1))

end CategoryTheory.Functor

namespace CategoryTheory.SimplicialCategory

/-- Degenerate case: the identity homotopy coherent natural transformation. -/
theorem HomotopyCoherentNatTrans.nonempty_refl {C : Type} [Category C] [SimplicialCategory C]
    {K : SSet.{0}} (F : K ⟶ SimplicialNerve C) : Nonempty (HomotopyCoherentNatTrans F F) :=
  ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

/-- The simplicial category `C[Δ¹]`, the simplicial thickening of `0 < 1`. -/
abbrev Thick2 : Type := SimplicialThickening (Fin 2)

/-- The homotopy coherent diagram of shape a point at the object `ε` of `C[Δ¹]`. -/
noncomputable def thickVertex (ε : Fin 2) : (Δ[0] : SSet.{0}) ⟶ SimplicialNerve Thick2 :=
  SSet.yonedaEquiv.symm
    (SimplicialThickening.functor (OrderHom.const (ULift.{0} (Fin 1)) ε) :
      EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1))) Thick2)

/-- The path `{0, 1}` from `0` to `1` in `C[Δ¹]` (indices lifted). -/
def path01 : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 2))) ⟶ ⟨⟨1⟩⟩ :=
  SimplicialThickening.Path.mk Set.univ (Set.mem_univ _) (Set.mem_univ _)
    (fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _)
    (fun k _ => show k.down ≤ (1 : Fin 2) from Fin.le_last _)

/-- Direction: in `C[Δ¹]` there is no homotopy coherent natural transformation from the point
diagram at `1` to the point diagram at `0` (`C[Δ¹](1, 0) = ∅`). -/
theorem HomotopyCoherentNatTrans.isEmpty_one_zero :
    IsEmpty (HomotopyCoherentNatTrans (thickVertex 1) (thickVertex 0)) := by
  refine ⟨fun H => ?_⟩
  let H' := SSet.Homotopy.toSimplicialObjectHomotopy H
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have h₁ := ConcreteCategory.congr_hom (H'.h_last_comp_δ_last 0) x
  have h₀ := ConcreteCategory.congr_hom (H'.h_zero_comp_δ_zero 0) x
  rw [CategoryTheory.comp_apply, show Fin.last 0 = (0 : Fin 1) from rfl] at h₁
  rw [CategoryTheory.comp_apply] at h₀
  generalize H'.h 0 x = w₀ at h₁ h₀
  let w : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 2))) Thick2 := w₀
  have a : (w.obj ⟨⟨0⟩⟩).as = 1 := congrArg (fun Φ :
    EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1))) Thick2 =>
      (Φ.obj ⟨⟨0⟩⟩).as) h₁
  have b : (w.obj ⟨⟨1⟩⟩).as = 0 := congrArg (fun Φ :
    EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1))) Thick2 =>
      (Φ.obj ⟨⟨0⟩⟩).as) h₀
  let p : ComposableArrows (w.obj ⟨⟨0⟩⟩ ⟶ w.obj ⟨⟨1⟩⟩) 0 :=
    (w.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ path01)
  have hle : (w.obj ⟨⟨0⟩⟩).as ≤ (w.obj ⟨⟨1⟩⟩).as := SimplicialThickening.Path.le (p.obj 0)
  rw [a, b] at hle
  exact absurd hle (by decide)

/-- Agreement: the Bousfield–Kan colimit weight is Dugger's `B_A`, `SSet.underNerveDiagram A`. -/
theorem bousfieldKanColimitWeight_eq_underNerveDiagram (A : Type v) [SmallCategory A] :
    bousfieldKanColimitWeight A = SSet.underNerveDiagram A :=
  rfl

/-- The Bousfield–Kan colimit weight is not constant: `N(0/A)ᵒᵖ` for `A = (0 → 1)` has two
distinct vertices, `id₀` and `0 → 1`. -/
theorem bousfieldKanColimitWeight_vertex_ne :
    ∃ x y : (bousfieldKanColimitWeight (Fin 2)).obj (op 0) _⦋0⦌, x ≠ y := by
  refine ⟨ComposableArrows.mk₀ (op (Under.mk (𝟙 (0 : Fin 2)))),
    ComposableArrows.mk₀ (op (Under.mk (homOfLE (Fin.zero_le (1 : Fin 2))))), fun h => ?_⟩
  have := congrArg (fun z : ComposableArrows (Under (0 : Fin 2))ᵒᵖ 0 => (z.obj 0).unop.right) h
  exact absurd this (by decide : ¬ ((0 : Fin 2) = 1))

/-- Orientation of the colimit weight: `N(0/A)ᵒᵖ` has an edge from `0 → 1` to `id₀` (the nerve of
the opposite of `0/A`). -/
theorem bousfieldKanColimitWeight_edge :
    ∃ e : (bousfieldKanColimitWeight (Fin 2)).obj (op 0) _⦋1⦌,
      ((show ComposableArrows (Under (0 : Fin 2))ᵒᵖ 1 from e).obj 0).unop.right = 1 ∧
      ((show ComposableArrows (Under (0 : Fin 2))ᵒᵖ 1 from e).obj 1).unop.right = 0 :=
  ⟨ComposableArrows.mk₁ (Under.homMk (homOfLE (Fin.zero_le (1 : Fin 2))) (Subsingleton.elim _ _) :
    Under.mk (𝟙 (0 : Fin 2)) ⟶ Under.mk (homOfLE (Fin.zero_le (1 : Fin 2)))).op, rfl, rfl⟩

/-- The Bousfield–Kan limit weight is not constant: `N(A/1)` for `A = (0 → 1)` has two distinct
vertices, `id₁` and `0 → 1`. -/
theorem bousfieldKanLimitWeight_vertex_ne :
    ∃ x y : (bousfieldKanLimitWeight (Fin 2)).obj 1 _⦋0⦌, x ≠ y := by
  refine ⟨ComposableArrows.mk₀ (Over.mk (𝟙 (1 : Fin 2))),
    ComposableArrows.mk₀ (Over.mk (homOfLE (Fin.zero_le (1 : Fin 2)))), fun h => ?_⟩
  have := congrArg (fun z : ComposableArrows (Over (1 : Fin 2)) 0 => (z.obj 0).left) h
  exact absurd this (by decide : ¬ ((1 : Fin 2) = 0))

section Classical

variable {M : Type u} [Category.{v} M] [SimplicialCategory M]

private theorem homEquiv'_comp {p m m' : M} (f : p ⟶ m) (g : m ⟶ m') :
    homEquiv' p m' (f ≫ g) = (((sHomFunctor M).obj (op p)).map g).app _ (homEquiv' p m f) := by
  have : eHomEquiv SSet.{v} (f ≫ g) = eHomEquiv SSet f ≫ eHomWhiskerLeft SSet p g := by
    simp only [eHomEquiv_comp, unitors_inv_equal, tensorHom_def, whiskerRight_id,
      Category.assoc, Iso.inv_hom_id_assoc, eHomWhiskerLeft]
  simp only [homEquiv', Equiv.trans_apply, this]
  rfl

private theorem homEquiv'_comp_left {m' m p : M} (g : m' ⟶ m) (f : m ⟶ p) :
    homEquiv' m' p (g ≫ f) =
      (((sHomFunctor M).flip.obj p).map g.op).app _ (homEquiv' m p f) := by
  have : eHomEquiv SSet.{v} (g ≫ f) = eHomEquiv SSet f ≫ eHomWhiskerRight SSet g p := by
    simp only [eHomEquiv_comp, unitors_inv_equal, tensorHom_def', id_whiskerLeft,
      unitors_equal, Category.assoc, Iso.inv_hom_id_assoc, eHomWhiskerRight]
  simp only [homEquiv', Equiv.trans_apply, this]
  rfl

/-- The vertices of `M(p, −)` are the morphisms out of `p`. -/
private noncomputable def vertexIso (p : M) :
    coyoneda.obj (op p) ≅
      (sHomFunctor M).obj (op p) ⋙ (evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌) :=
  NatIso.ofComponents (fun m => (homEquiv' p m).toIso) (fun g => by
    ext f
    exact homEquiv'_comp f g)

/-- The vertices of `M(−, p)` are the morphisms into `p`. -/
private noncomputable def vertexIso' (p : M) :
    yoneda.obj p ≅
      (sHomFunctor M).flip.obj p ⋙ (evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌) :=
  NatIso.ofComponents (fun m => (homEquiv' m.unop p).toIso) (fun g => by
    ext f
    exact homEquiv'_comp_left g.unop f)

/-- A classical homotopy colimit is unique up to isomorphism (Yoneda on vertices). -/
theorem ClassicalHomotopyColimit.nonempty_pt_iso {A : Type v} [SmallCategory A] {F : A ⥤ M}
    (c c' : ClassicalHomotopyColimit F) : Nonempty (c.pt ≅ c'.pt) :=
  ⟨(Coyoneda.fullyFaithful.preimageIso (vertexIso c.pt ≪≫
    Functor.isoWhiskerRight (c.iso ≪≫ c'.iso.symm) _ ≪≫ (vertexIso c'.pt).symm)).unop.symm⟩

/-- A classical homotopy limit is unique up to isomorphism (Yoneda on vertices). -/
theorem ClassicalHomotopyLimit.nonempty_pt_iso {A : Type v} [SmallCategory A] {F : A ⥤ M}
    (c c' : ClassicalHomotopyLimit F) : Nonempty (c.pt ≅ c'.pt) :=
  ⟨Yoneda.fullyFaithful.preimageIso (vertexIso' c.pt ≪≫
    Functor.isoWhiskerRight (c.iso ≪≫ c'.iso.symm) _ ≪≫ (vertexIso' c'.pt).symm)⟩

/-- Degenerate case: a classical homotopy colimit of the empty diagram has `M(pt, m) ≅ Δ[0]`
(the only homotopy coherent cocone is the empty one). -/
theorem ClassicalHomotopyColimit.nonempty_sHom_iso_of_isEmpty
    (F : Discrete PEmpty ⥤ M) (c : ClassicalHomotopyColimit F) (m : M) :
    Nonempty (((sHomFunctor M).obj (op c.pt)).obj m ≅ Δ[0]) := by
  have t : IsTerminal ((homotopyCoherentCocones F).obj m) :=
    IsTerminal.ofUniqueHom (fun _ => end_.lift (fun j => j.unop.as.elim)
      (fun j => j.unop.as.elim)) (fun _ _ => end_.hom_ext (fun j => j.unop.as.elim))
  exact ⟨c.iso.app m ≪≫ t.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀⟩

/-- Degenerate case: a classical homotopy limit of the empty diagram has `M(m, pt) ≅ Δ[0]`. -/
theorem ClassicalHomotopyLimit.nonempty_sHom_iso_of_isEmpty
    (F : Discrete PEmpty ⥤ M) (c : ClassicalHomotopyLimit F) (m : M) :
    Nonempty (((sHomFunctor M).obj (op m)).obj c.pt ≅ Δ[0]) := by
  have t : IsTerminal ((homotopyCoherentCones F).obj (op m)) :=
    IsTerminal.ofUniqueHom (fun _ => end_.lift (fun j => j.as.elim)
      (fun j => j.as.elim)) (fun _ _ => end_.hom_ext (fun j => j.as.elim))
  exact ⟨c.iso.app (op m) ≪≫ t.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀⟩

variable {A : Type v} [SmallCategory A]

/-- The vertices of `hcCocones(F, m)` are the natural transformations `N(−/A)ᵒᵖ ⇒ M(F−, m)`, the
homotopy coherent cocones of Vogt and Cordier–Porter (a vertex of the end is its family of end
projections, `π_app_vertexEquiv_symm`). -/
noncomputable def homotopyCoherentCocones.vertexEquiv (F : A ⥤ M) (m : M) :
    ((homotopyCoherentCocones F).obj m) _⦋0⦌ ≃
      (bousfieldKanColimitWeight A ⟶ F.op ⋙ (sHomFunctor M).flip.obj m) :=
  (homEquiv' (C := DiagramCategory SSet.{v} Aᵒᵖ) (bousfieldKanColimitWeight A)
    (F.op ⋙ (sHomFunctor M).flip.obj m)).symm

/-- The end projection at `a` of the vertex of `hcCocones(F, m)` given by `τ` is the component
`τ_a : N(a/A)ᵒᵖ ⟶ M(F a, m)`, as a vertex of the internal hom. -/
theorem homotopyCoherentCocones.π_app_vertexEquiv_symm (F : A ⥤ M) (m : M)
    (τ : bousfieldKanColimitWeight A ⟶ F.op ⋙ (sHomFunctor M).flip.obj m) (a : Aᵒᵖ) :
    (Enriched.FunctorCategory.enrichedHomπ SSet.{v} (bousfieldKanColimitWeight A)
      (F.op ⋙ (sHomFunctor M).flip.obj m) a).app _ ((vertexEquiv F m).symm τ) =
      homEquiv' _ _ (τ.app a) :=
  congrArg (fun f => SSet.unitHomEquiv _ f)
    (Enriched.FunctorCategory.homEquiv_apply_π SSet.{v} τ a)

/-- The vertices of `hcCones(m, F)` are the natural transformations `N(A/−) ⇒ M(m, F−)` (a vertex
of the end is its family of end projections, `π_app_vertexEquiv_symm`). -/
noncomputable def homotopyCoherentCones.vertexEquiv (F : A ⥤ M) (m : M) :
    ((homotopyCoherentCones F).obj (op m)) _⦋0⦌ ≃
      (bousfieldKanLimitWeight A ⟶ F ⋙ (sHomFunctor M).obj (op m)) :=
  (homEquiv' (C := DiagramCategory SSet.{v} A) (bousfieldKanLimitWeight A)
    (F ⋙ (sHomFunctor M).obj (op m))).symm

/-- The end projection at `a` of the vertex of `hcCones(m, F)` given by `τ` is the component
`τ_a : N(A/a) ⟶ M(m, F a)`, as a vertex of the internal hom. -/
theorem homotopyCoherentCones.π_app_vertexEquiv_symm (F : A ⥤ M) (m : M)
    (τ : bousfieldKanLimitWeight A ⟶ F ⋙ (sHomFunctor M).obj (op m)) (a : A) :
    (Enriched.FunctorCategory.enrichedHomπ SSet.{v} (bousfieldKanLimitWeight A)
      (F ⋙ (sHomFunctor M).obj (op m)) a).app _ ((vertexEquiv F m).symm τ) =
      homEquiv' _ _ (τ.app a) :=
  congrArg (fun f => SSet.unitHomEquiv _ f)
    (Enriched.FunctorCategory.homEquiv_apply_π SSet.{v} τ a)

end Classical

end CategoryTheory.SimplicialCategory

namespace CategoryTheory.SimplicialCategory.PrepWitness

section Contractible

/-- The pointwise minimum of two simplices `[m] → [1]` of `Δ[1]`. -/
def minHom {m : SimplexCategory} (a x : m ⟶ ⦋1⦌) : m ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ min (a.toOrderHom i) (x.toOrderHom i),
    fun _ _ hij ↦ min_le_min (a.toOrderHom.monotone hij) (x.toOrderHom.monotone hij)⟩

/-- The map `Δ[1] → Δ[0]`. -/
def toPoint : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _

/-- The vertex `0 : Δ[0] → Δ[1]`. -/
noncomputable def vertexZero : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)

/-- The homotopy `Δ[1] × Δ[1] → Δ[1]`, `(t, x) ↦ min t x`, as a `1`-simplex of the hom-space
`sHom Δ[1] Δ[1]`. -/
noncomputable def minHomotopy : sHom (Δ[1] : SSet.{0}) Δ[1] _⦋1⦌ :=
  ({ app _ a := TypeCat.ofHom fun x ↦
        SSet.stdSimplex.objEquiv.symm (minHom a.unop (SSet.stdSimplex.objEquiv x))
     naturality _ _ := rfl } :
    (Δ[1] : SSet.{0}).HomObj Δ[1] (coyoneda.obj (op (op ⦋1⦌))))

theorem minHomotopy_src :
    (sHom (Δ[1] : SSet.{0}) Δ[1]).δ 1 minHomotopy = homEquiv' _ _ (toPoint ≫ vertexZero) := by
  refine Functor.HomObj.ext (funext fun c ↦ funext fun a ↦ ?_)
  ext x
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  change min _ _ = (0 : Fin 2)
  have h : ∀ j : Fin 1, (SimplexCategory.δ (1 : Fin 2)).toOrderHom j = 0 := by decide
  exact le_antisymm ((min_le_left _ _).trans (h _).le) (Fin.zero_le _)

theorem minHomotopy_tgt :
    (sHom (Δ[1] : SSet.{0}) Δ[1]).δ 0 minHomotopy = homEquiv' _ _ (𝟙 _) := by
  refine Functor.HomObj.ext (funext fun c ↦ funext fun a ↦ ?_)
  ext x
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  change min _ _ = (SSet.stdSimplex.objEquiv x).toOrderHom i
  have h : ∀ j : Fin 1, (SimplexCategory.δ (0 : Fin 2)).toOrderHom j = 1 := by decide
  exact min_eq_right ((Fin.le_last _).trans (h _).ge)

/-- `Δ[1]` is contractible: `Δ[1] → Δ[0]` is a simplicial homotopy equivalence in `SSet` with
homotopy inverse the vertex `0`; the homotopy `gf ⇒ 1` is `(t, x) ↦ min t x` and `fg = 1`
(Riehl, *Categorical homotopy theory*, p. 42). Not an isomorphism
(`homotopyEquivStdSimplexOne_prepWitness_not_isIso`).
Catalogue: ht-def-simplicial-homotopy-equivalence-2. -/
noncomputable def homotopyEquivStdSimplexOne_prepWitness :
    HomotopyEquiv (Δ[1] : SSet.{0}) Δ[0] where
  hom := toPoint
  inv := vertexZero
  homInvHomotopy := ⟨minHomotopy, minHomotopy_src, minHomotopy_tgt⟩
  invHomHomotopy := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (vertexZero ≫ toPoint) (𝟙 _)]
    exact SSet.Edge.id _

/-- The witness is not an isomorphism: `toPoint` is not injective on vertices. -/
theorem homotopyEquivStdSimplexOne_prepWitness_not_isIso :
    ¬ IsIso homotopyEquivStdSimplexOne_prepWitness.hom := by
  intro h
  have hm : Mono toPoint := inferInstanceAs (Mono homotopyEquivStdSimplexOne_prepWitness.hom)
  have e := (mono_iff_injective (toPoint.app (op ⦋0⦌))).1
    (inferInstance : Mono (toPoint.app (op ⦋0⦌)))
    (a₁ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (a₂ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (by
      have : Unique ((Δ[0] : SSet.{0}) _⦋0⦌) := SSet.stdSimplex.objEquiv.unique
      exact Subsingleton.elim _ _)
  have := congrArg (fun y ↦ (SSet.stdSimplex.objEquiv y).toOrderHom 0) e
  exact absurd this (by decide)

end Contractible

section Holim

open Enriched.FunctorCategory

/-- Currying `X ⊗ K ⟶ Y` to `K ⟶ sHom X Y`. -/
def cur {X K Y : SSet.{v}} (f : X ⊗ K ⟶ Y) : K ⟶ sHom X Y :=
  (FunctorToTypes.functorHomEquiv X K Y).symm f

/-- Evaluation `X ⊗ sHom X Y ⟶ Y`. -/
def ev (X Y : SSet.{v}) : X ⊗ sHom X Y ⟶ Y := FunctorToTypes.functorHomEquiv X _ Y (𝟙 _)

/-- The exchange `X ⊗ (Y ⊗ K) ⟶ Y ⊗ (X ⊗ K)`. -/
def swap12 (X Y K : SSet.{v}) : X ⊗ (Y ⊗ K) ⟶ Y ⊗ (X ⊗ K) where
  app _ := TypeCat.ofHom fun p ↦ (p.2.1, p.1, p.2.2)
  naturality _ _ _ := rfl

theorem sHom_map_app {X Y : SSet.{v}} {c d e : SimplexCategoryᵒᵖ} (g : c ⟶ d)
    (h : (sHom X Y).obj c) (θ : d ⟶ e) (x : X.obj e) :
    ((sHom X Y).map g h).app e θ x = h.app e (g ≫ θ) x := rfl

theorem homObj_nat {X Y : SSet.{v}} {c d e : SimplexCategoryᵒᵖ} (h : (sHom X Y).obj c)
    (θ : c ⟶ d) (g : d ⟶ e) (x : X.obj d) :
    h.app e (θ ≫ g) (X.map g x) = Y.map g (h.app d θ x) :=
  ConcreteCategory.congr_hom (h.naturality g θ) x

/-- Simplices of an end of simplicial sets are determined by their projections. -/
theorem end_elem_ext {J : Type v} [SmallCategory J] {D : Jᵒᵖ ⥤ J ⥤ SSet.{v}} [HasEnd D]
    {c : SimplexCategoryᵒᵖ} {u u' : (end_ D).obj c}
    (h : ∀ j, (end_.π D j).app c u = (end_.π D j).app c u') : u = u' := by
  induction c using Opposite.rec with | op c => ?_
  induction c using SimplexCategory.rec with | _ n => ?_
  apply SSet.yonedaEquiv.symm.injective
  refine end_.hom_ext fun j ↦ SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact h j

variable {A : Type v} [SmallCategory A] (W F : A ⥤ SSet.{v}) (m : SSet.{v})

/-- `a ↦ sHom m (F a)`. -/
noncomputable abbrev homFrom : A ⥤ SSet.{v} := F ⋙ (sHomFunctor SSet.{v}).obj (op m)

/-- The components of `sHom m (∫_a [W a, F a]) ⟶ ∫_a [W a, [m, F a]]`. -/
noncomputable def fwdComp (a : A) :
    sHom m (enrichedHom SSet.{v} W F) ⟶ sHom (W.obj a) ((homFrom F m).obj a) :=
  cur (cur (swap12 m (W.obj a) _ ≫ W.obj a ◁ (ev m _ ≫ enrichedHomπ SSet.{v} W F a) ≫
    ev (W.obj a) (F.obj a)))

theorem fwdComp_app {a : A} {c : SimplexCategoryᵒᵖ}
    (x : (sHom m (enrichedHom SSet.{v} W F)).obj c) {d : SimplexCategoryᵒᵖ} (θ : c ⟶ d)
    (w : (W.obj a).obj d) {e : SimplexCategoryᵒᵖ} (η : d ⟶ e) (y : m.obj e) :
    ((((fwdComp W F m a).app c x).app d θ w).app e η y) =
      ((enrichedHomπ SSet.{v} W F a).app e
        (((sHom m _).map η ((sHom m _).map θ x)).app e (𝟙 e) y)).app e (𝟙 e)
        ((W.obj a).map η w) := rfl

theorem fwdComp_wedge {a b : A} (f : a ⟶ b) :
    fwdComp W F m a ≫ eHomWhiskerLeft SSet.{v} (W.obj a) ((homFrom F m).map f) =
      fwdComp W F m b ≫ eHomWhiskerRight SSet.{v} (W.map f) ((homFrom F m).obj b) := by
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Functor.HomObj.ext (funext fun d ↦ funext fun θ ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  refine Functor.HomObj.ext (funext fun e ↦ funext fun η ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  exact (congrArg (fun φ ↦ (φ.app e (((sHom m _).map η ((sHom m _).map θ x)).app e (𝟙 e) y)).app
    e (𝟙 e) ((W.obj a).map η w)) (enrichedHom_condition SSet.{v} W F f)).trans
    (congrArg (fun w' ↦ ((enrichedHomπ SSet.{v} W F b).app e
      (((sHom m _).map η ((sHom m _).map θ x)).app e (𝟙 e) y)).app e (𝟙 e) w')
      (NatTrans.naturality_apply (W.map f) η w))

/-- `sHom m (∫_a [W a, F a]) ⟶ ∫_a [W a, [m, F a]]`. -/
noncomputable def fwd : sHom m (enrichedHom SSet.{v} W F) ⟶ enrichedHom SSet.{v} W (homFrom F m) :=
  end_.lift (fwdComp W F m) fun _ _ f ↦ fwdComp_wedge W F m f

theorem fwd_π (a : A) : fwd W F m ≫ enrichedHomπ SSet.{v} W (homFrom F m) a = fwdComp W F m a :=
  end_.lift_π _ _ a

/-- The components of `m ⊗ ∫_a [W a, [m, F a]] ⟶ ∫_a [W a, F a]`. -/
noncomputable def bwdComp (a : A) :
    m ⊗ enrichedHom SSet.{v} W (homFrom F m) ⟶ sHom (W.obj a) (F.obj a) :=
  cur (swap12 (W.obj a) m _ ≫ m ◁ (W.obj a ◁ enrichedHomπ SSet.{v} W (homFrom F m) a ≫
    ev (W.obj a) ((homFrom F m).obj a)) ≫ ev m (F.obj a))

theorem bwdComp_app {a : A} {c : SimplexCategoryᵒᵖ} (y : m.obj c)
    (z : (enrichedHom SSet.{v} W (homFrom F m)).obj c) {d : SimplexCategoryᵒᵖ} (θ : c ⟶ d)
    (w : (W.obj a).obj d) :
    ((bwdComp W F m a).app c (y, z)).app d θ w =
      (((enrichedHomπ SSet.{v} W (homFrom F m) a).app d
        ((enrichedHom SSet.{v} W (homFrom F m)).map θ z)).app d (𝟙 d) w).app d (𝟙 d)
        (m.map θ y) := rfl

theorem bwdComp_wedge {a b : A} (f : a ⟶ b) :
    bwdComp W F m a ≫ eHomWhiskerLeft SSet.{v} (W.obj a) (F.map f) =
      bwdComp W F m b ≫ eHomWhiskerRight SSet.{v} (W.map f) (F.obj b) := by
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun ⟨y, z⟩ ↦ ?_)
  refine Functor.HomObj.ext (funext fun d ↦ funext fun θ ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  exact congrArg (fun φ ↦ ((φ.app d ((enrichedHom SSet.{v} W (homFrom F m)).map θ z)).app d
    (𝟙 d) w).app d (𝟙 d) (m.map θ y)) (enrichedHom_condition SSet.{v} W (homFrom F m) f)

/-- `m ⊗ ∫_a [W a, [m, F a]] ⟶ ∫_a [W a, F a]`. -/
noncomputable def bwdLift : m ⊗ enrichedHom SSet.{v} W (homFrom F m) ⟶ enrichedHom SSet.{v} W F :=
  end_.lift (bwdComp W F m) fun _ _ f ↦ bwdComp_wedge W F m f

theorem bwdLift_π (a : A) : bwdLift W F m ≫ enrichedHomπ SSet.{v} W F a = bwdComp W F m a :=
  end_.lift_π _ _ a

/-- `∫_a [W a, [m, F a]] ⟶ sHom m (∫_a [W a, F a])`. -/
noncomputable def bwd : enrichedHom SSet.{v} W (homFrom F m) ⟶ sHom m (enrichedHom SSet.{v} W F) :=
  cur (bwdLift W F m)

theorem fwd_bwd : fwd W F m ≫ bwd W F m = 𝟙 _ := by
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Functor.HomObj.ext (funext fun d ↦ funext fun θ ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  refine end_elem_ext fun a ↦ ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (bwdLift_π W F m a) d)
    (show (m ⊗ enrichedHom SSet.{v} W (homFrom F m)).obj d from
      (y, (enrichedHom SSet.{v} W (homFrom F m)).map θ ((fwd W F m).app c x)))).trans ?_
  refine Functor.HomObj.ext (funext fun e ↦ funext fun η ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  rw [bwdComp_app, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
    ← NatTrans.comp_app_apply, fwd_π, fwdComp_app]
  simp only [Functor.map_id_apply, sHom_map_app, Category.comp_id, NatTrans.id_app]
  rw [homObj_nat, NatTrans.naturality_apply, sHom_map_app, Category.comp_id]
  rfl

theorem bwd_app_app {c : SimplexCategoryᵒᵖ} (z : (enrichedHom SSet.{v} W (homFrom F m)).obj c)
    {d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (y : m.obj d) :
    ((bwd W F m).app c z).app d θ y =
      (bwdLift W F m).app d (y, (enrichedHom SSet.{v} W (homFrom F m)).map θ z) := rfl

theorem π_bwdLift_app (a : A) {d : SimplexCategoryᵒᵖ} (y : m.obj d)
    (z : (enrichedHom SSet.{v} W (homFrom F m)).obj d) :
    (enrichedHomπ SSet.{v} W F a).app d ((bwdLift W F m).app d (y, z)) =
      (bwdComp W F m a).app d (y, z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (bwdLift_π W F m a) d) _

theorem bwd_fwd : bwd W F m ≫ fwd W F m = 𝟙 _ := by
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine end_elem_ext fun a ↦ ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (fwd_π W F m a) c)
    ((bwd W F m).app c z)).trans ?_
  refine Functor.HomObj.ext (funext fun d ↦ funext fun θ ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  refine Functor.HomObj.ext (funext fun e ↦ funext fun η ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  rw [fwdComp_app, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, bwd_app_app,
    π_bwdLift_app, bwdComp_app]
  simp only [Functor.map_id_apply, NatTrans.id_app]
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, sHom_map_app, sHom_map_app,
    Category.comp_id, homObj_nat]
  let H : Functor.HomObj (W.obj a) (sHom m (F.obj a)) (coyoneda.obj (op c)) :=
    (enrichedHomπ SSet.{v} W (homFrom F m) a).app c z
  exact congrArg (fun t ↦ (H.app d θ w).app e t y) (Category.comp_id η)

/-- `sHom m (∫_a [W a, F a]) ≅ ∫_a [W a, [m, F a]]`. -/
noncomputable def isoAt :
    sHom m (enrichedHom SSet.{v} W F) ≅ enrichedHom SSet.{v} W (homFrom F m) :=
  ⟨fwd W F m, bwd W F m, fwd_bwd W F m, bwd_fwd W F m⟩

theorem fwd_π_app (a : A) {c : SimplexCategoryᵒᵖ} (x : (sHom m (enrichedHom SSet.{v} W F)).obj c) :
    (enrichedHomπ SSet.{v} W (homFrom F m) a).app c ((fwd W F m).app c x) =
      (fwdComp W F m a).app c x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fwd_π W F m a) c) x

variable {W} in
theorem diag_whiskerLeft_π {G G' : A ⥤ SSet.{v}} (τ : G ⟶ G') (a : A) :
    eHomWhiskerLeft SSet.{v} (C := DiagramCategory SSet.{v} A) W τ ≫
      enrichedHomπ SSet.{v} W G' a =
    enrichedHomπ SSet.{v} W G a ≫ eHomWhiskerLeft SSet.{v} (W.obj a) (τ.app a) := by
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (enrichedComp_π SSet.{v} W G G' a) c)
    (show (enrichedHom SSet.{v} W G ⊗ enrichedHom SSet.{v} G G').obj c from
      (u, (homEquiv SSet.{v} τ).app c PUnit.unit))).trans
    (congrArg (fun t ↦ (eComp SSet.{v} (W.obj a) (G.obj a) (G'.obj a)).app c
      ((enrichedHomπ SSet.{v} W G a).app c u, t))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (homEquiv_apply_π SSet.{v} τ a) c)
        PUnit.unit))

/-- The classical (Bousfield–Kan) homotopy limit of a diagram of simplicial sets: the end
`∫_a [N(A/a), F a]`, representing homotopy coherent cones.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
noncomputable def classicalHomotopyLimit (F : A ⥤ SSet.{v}) : ClassicalHomotopyLimit F where
  pt := enrichedHom SSet.{v} (bousfieldKanLimitWeight A) F
  iso := NatIso.ofComponents (fun m ↦ isoAt (bousfieldKanLimitWeight A) F m.unop)
    fun {m m'} g ↦ by
      refine end_.hom_ext fun a ↦
        NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (fwd_π (bousfieldKanLimitWeight A) F m'.unop a) c) _).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (diag_whiskerLeft_π (W := bousfieldKanLimitWeight A)
          (Functor.whiskerLeft F ((sHomFunctor SSet.{v}).map g)) a) c) _).symm
      refine Eq.trans ?_ (congrArg (fun t ↦ (eHomWhiskerLeft SSet.{v}
        ((bousfieldKanLimitWeight A).obj a) ((F.whiskerLeft ((sHomFunctor SSet.{v}).map g)).app
          a)).app c t) (fwd_π_app (bousfieldKanLimitWeight A) F m.unop a x).symm)
      rfl

end Holim

section Hocolim

open Enriched.FunctorCategory

variable {A : Type v} [SmallCategory A] (W : Aᵒᵖ ⥤ SSet.{v}) (F : A ⥤ SSet.{v}) (m : SSet.{v})

/-- The bifunctor `(a, b) ↦ W a ⊗ F b`. -/
noncomputable abbrev tensorBifunctor : Aᵒᵖ ⥤ A ⥤ SSet.{v} :=
  W ⋙ curriedTensor SSet.{v} ⋙ (Functor.whiskeringLeft A SSet.{v} SSet.{v}).obj F

/-- The functor tensor product `W ⊗_A F = ∫^a W a ⊗ F a`. -/
noncomputable abbrev funTensor : SSet.{v} := coend (tensorBifunctor W F)

/-- `a ↦ sHom (F a) m`. -/
noncomputable abbrev homTo : Aᵒᵖ ⥤ SSet.{v} := F.op ⋙ (sHomFunctor SSet.{v}).flip.obj m

/-- `X ⊗ (Y ⊗ K) ⟶ (Y ⊗ X) ⊗ K`. -/
def rearr (X Y K : SSet.{v}) : X ⊗ (Y ⊗ K) ⟶ (Y ⊗ X) ⊗ K where
  app _ := TypeCat.ofHom fun p ↦ ((p.2.1, p.1), p.2.2)
  naturality _ _ _ := rfl

/-- `X ⊗ (Y ⊗ Z) ⟶ Z ⊗ (Y ⊗ X)`. -/
def reverse3 (X Y Z : SSet.{v}) : X ⊗ (Y ⊗ Z) ⟶ Z ⊗ (Y ⊗ X) where
  app _ := TypeCat.ofHom fun p ↦ (p.2.2, p.2.1, p.1)
  naturality _ _ _ := rfl

/-- `X ⊗ Y ⟶ Y ⊗ X`. -/
def swap (X Y : SSet.{v}) : X ⊗ Y ⟶ Y ⊗ X where
  app _ := TypeCat.ofHom fun p ↦ (p.2, p.1)
  naturality _ _ _ := rfl

/-- The transpose `C ⟶ sHom K m` of `K ⟶ sHom C m`. -/
def transpose {C K : SSet.{v}} (f : K ⟶ sHom C m) : C ⟶ sHom K m :=
  cur (swap K C ≫ FunctorToTypes.functorHomEquiv C K m f)

theorem transpose_app {C K : SSet.{v}} (f : K ⟶ sHom C m) {c : SimplexCategoryᵒᵖ} (u : C.obj c)
    {d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (k : K.obj d) :
    ((transpose m f).app c u).app d θ k = (f.app d k).app d (𝟙 d) (C.map θ u) := rfl

theorem hom_eq_transpose {C K : SSet.{v}} (f : K ⟶ sHom C m) {c : SimplexCategoryᵒᵖ}
    (k : K.obj c) {d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (u : C.obj d) :
    (f.app c k).app d θ u = ((transpose m f).app d u).app d (𝟙 d) (K.map θ k) := by
  rw [transpose_app, Functor.map_id_apply, NatTrans.naturality_apply, sHom_map_app,
    Category.comp_id]

/-- Maps into `sHom (W ⊗_A F) m` are determined on the summands `W a ⊗ F a`. -/
theorem coendHom_ext {K : SSet.{v}} {f g : K ⟶ sHom (funTensor W F) m}
    (H : ∀ (j : A) (d : SimplexCategoryᵒᵖ) (k : K.obj d) (p : (W.obj (op j) ⊗ F.obj j).obj d),
      (f.app d k).app d (𝟙 d) ((coend.ι (tensorBifunctor W F) j).app d p) =
        (g.app d k).app d (𝟙 d) ((coend.ι (tensorBifunctor W F) j).app d p)) : f = g := by
  have htr : transpose m f = transpose m g := by
    refine coend.hom_ext fun j ↦
      NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    refine Functor.HomObj.ext (funext fun d ↦ funext fun θ ↦ ?_)
    refine ConcreteCategory.hom_ext _ _ fun k ↦ ?_
    have hn := NatTrans.naturality_apply (coend.ι (tensorBifunctor W F) j) θ p
    exact (congrArg (fun u ↦ (f.app d k).app d (𝟙 d) u) hn.symm).trans ((H j d k _).trans
      (congrArg (fun u ↦ (g.app d k).app d (𝟙 d) u) hn))
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_)
  refine Functor.HomObj.ext (funext fun d ↦ funext fun θ ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun u ↦ ?_
  rw [hom_eq_transpose, hom_eq_transpose m g, htr]

/-- The components of `sHom (W ⊗_A F) m ⟶ ∫_a [W a, [F a, m]]`. -/
noncomputable def cfwdComp (a : Aᵒᵖ) :
    sHom (funTensor W F) m ⟶ sHom (W.obj a) ((homTo F m).obj a) :=
  cur (cur (rearr (F.obj a.unop) (W.obj a) _ ≫ coend.ι (tensorBifunctor W F) a.unop ▷ _ ≫
    ev (funTensor W F) m))

theorem cfwdComp_app {a : Aᵒᵖ} {c : SimplexCategoryᵒᵖ} (x : (sHom (funTensor W F) m).obj c)
    {d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (w : (W.obj a).obj d) {e : SimplexCategoryᵒᵖ}
    (η : d ⟶ e) (y : (F.obj a.unop).obj e) :
    (((cfwdComp W F m a).app c x).app d θ w).app e η y =
      ((sHom _ m).map η ((sHom _ m).map θ x)).app e (𝟙 e)
        ((coend.ι (tensorBifunctor W F) a.unop).app e ((W.obj a).map η w, y)) := rfl

theorem cfwdComp_wedge {a b : Aᵒᵖ} (f : a ⟶ b) :
    cfwdComp W F m a ≫ eHomWhiskerLeft SSet.{v} (W.obj a) ((homTo F m).map f) =
      cfwdComp W F m b ≫ eHomWhiskerRight SSet.{v} (W.map f) ((homTo F m).obj b) := by
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Functor.HomObj.ext (funext fun d ↦ funext fun θ ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  refine Functor.HomObj.ext (funext fun e ↦ funext fun η ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
    (coend.condition (tensorBifunctor W F) f.unop) e)
    (show (W.obj a ⊗ F.obj b.unop).obj e from ((W.obj a).map η w, y))
  exact (congrArg (fun u ↦ ((sHom _ m).map η ((sHom _ m).map θ x)).app e (𝟙 e) u) hc).symm.trans
    (congrArg (fun w' ↦ ((sHom _ m).map η ((sHom _ m).map θ x)).app e (𝟙 e)
      ((coend.ι (tensorBifunctor W F) b.unop).app e (w', y)))
      (NatTrans.naturality_apply (W.map f) η w))

/-- `sHom (W ⊗_A F) m ⟶ ∫_a [W a, [F a, m]]`. -/
noncomputable def cfwd : sHom (funTensor W F) m ⟶ enrichedHom SSet.{v} W (homTo F m) :=
  end_.lift (cfwdComp W F m) fun _ _ f ↦ cfwdComp_wedge W F m f

theorem cfwd_π (a : Aᵒᵖ) :
    cfwd W F m ≫ enrichedHomπ SSet.{v} W (homTo F m) a = cfwdComp W F m a :=
  end_.lift_π _ _ a

theorem cfwd_π_app (a : Aᵒᵖ) {c : SimplexCategoryᵒᵖ} (x : (sHom (funTensor W F) m).obj c) :
    (enrichedHomπ SSet.{v} W (homTo F m) a).app c ((cfwd W F m).app c x) =
      (cfwdComp W F m a).app c x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (cfwd_π W F m a) c) x

/-- The components of `W ⊗_A F ⟶ sHom (∫_a [W a, [F a, m]]) m`. -/
noncomputable def cbwdComp (j : A) :
    W.obj (op j) ⊗ F.obj j ⟶ sHom (enrichedHom SSet.{v} W (homTo F m)) m :=
  cur (reverse3 _ (W.obj (op j)) (F.obj j) ≫ F.obj j ◁
    (W.obj (op j) ◁ enrichedHomπ SSet.{v} W (homTo F m) (op j) ≫
      ev (W.obj (op j)) ((homTo F m).obj (op j))) ≫ ev (F.obj j) m)

theorem cbwdComp_app {j : A} {d : SimplexCategoryᵒᵖ} (w : (W.obj (op j)).obj d)
    (y : (F.obj j).obj d) {e : SimplexCategoryᵒᵖ} (η : d ⟶ e)
    (z : (enrichedHom SSet.{v} W (homTo F m)).obj e) :
    ((cbwdComp W F m j).app d (w, y)).app e η z =
      (((enrichedHomπ SSet.{v} W (homTo F m) (op j)).app e z).app e (𝟙 e)
        ((W.obj (op j)).map η w)).app e (𝟙 e) ((F.obj j).map η y) := rfl

theorem cbwdComp_cond {i j : A} (g : i ⟶ j) :
    ((tensorBifunctor W F).map g.op).app i ≫ cbwdComp W F m i =
      ((tensorBifunctor W F).obj (op j)).map g ≫ cbwdComp W F m j := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨w, y⟩ ↦ ?_)
  refine Functor.HomObj.ext (funext fun e ↦ funext fun η ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  show (((enrichedHomπ SSet.{v} W (homTo F m) (op i)).app e z).app e (𝟙 e)
      ((W.obj (op i)).map η ((W.map g.op).app d w))).app e (𝟙 e) ((F.obj i).map η y) =
    (((enrichedHomπ SSet.{v} W (homTo F m) (op j)).app e z).app e (𝟙 e)
      ((W.obj (op j)).map η w)).app e (𝟙 e) ((F.obj j).map η ((F.map g).app d y))
  rw [← NatTrans.naturality_apply (W.map g.op) η w, ← NatTrans.naturality_apply (F.map g) η y]
  exact (congrArg (fun φ ↦ ((φ.app e z).app e (𝟙 e) ((W.obj (op j)).map η w)).app e (𝟙 e)
    ((F.obj i).map η y)) (enrichedHom_condition SSet.{v} W (homTo F m) g.op)).symm

/-- `W ⊗_A F ⟶ sHom (∫_a [W a, [F a, m]]) m`. -/
noncomputable def cbwdT : funTensor W F ⟶ sHom (enrichedHom SSet.{v} W (homTo F m)) m :=
  coend.desc (cbwdComp W F m) fun _ _ g ↦ cbwdComp_cond W F m g

theorem cbwdT_ι (j : A) : coend.ι (tensorBifunctor W F) j ≫ cbwdT W F m = cbwdComp W F m j :=
  coend.ι_desc _ _ j

theorem cbwdT_ι_app (j : A) {d : SimplexCategoryᵒᵖ} (p : (W.obj (op j) ⊗ F.obj j).obj d) :
    (cbwdT W F m).app d ((coend.ι (tensorBifunctor W F) j).app d p) =
      (cbwdComp W F m j).app d p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (cbwdT_ι W F m j) d) p

/-- `∫_a [W a, [F a, m]] ⟶ sHom (W ⊗_A F) m`. -/
noncomputable def cbwd : enrichedHom SSet.{v} W (homTo F m) ⟶ sHom (funTensor W F) m :=
  cur (swap _ _ ≫ _ ◁ cbwdT W F m ≫ ev _ m)

theorem cbwd_app_app {c : SimplexCategoryᵒᵖ} (z : (enrichedHom SSet.{v} W (homTo F m)).obj c)
    {d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (u : (funTensor W F).obj d) :
    ((cbwd W F m).app c z).app d θ u =
      ((cbwdT W F m).app d u).app d (𝟙 d) ((enrichedHom SSet.{v} W (homTo F m)).map θ z) := rfl

theorem cfwd_cbwd : cfwd W F m ≫ cbwd W F m = 𝟙 _ := by
  refine coendHom_ext W F m fun j d x ⟨w, y⟩ ↦ ?_
  change ((cbwd W F m).app d ((cfwd W F m).app d x)).app d (𝟙 d) _ = x.app d (𝟙 d) _
  rw [cbwd_app_app]
  erw [cbwdT_ι_app]
  rw [cbwdComp_app, Functor.map_id_apply,
    Functor.map_id_apply, Functor.map_id_apply, cfwd_π_app, cfwdComp_app,
    Functor.map_id_apply, Functor.map_id_apply, Functor.map_id_apply]

theorem cbwd_cfwd : cbwd W F m ≫ cfwd W F m = 𝟙 _ := by
  refine NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine end_elem_ext fun a ↦ ?_
  refine (cfwd_π_app W F m a ((cbwd W F m).app c z)).trans ?_
  refine Functor.HomObj.ext (funext fun d ↦ funext fun θ ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  refine Functor.HomObj.ext (funext fun e ↦ funext fun η ↦ ?_)
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  rw [cfwdComp_app, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, cbwd_app_app]
  erw [cbwdT_ι_app]
  rw [cbwdComp_app]
  simp only [Functor.map_id_apply, NatTrans.id_app]
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, sHom_map_app, sHom_map_app,
    Category.comp_id, homObj_nat]
  let H : Functor.HomObj (W.obj a) (sHom (F.obj a.unop) m) (coyoneda.obj (op c)) :=
    (enrichedHomπ SSet.{v} W (homTo F m) a).app c z
  exact congrArg (fun t ↦ (H.app d θ w).app e t y) (Category.comp_id η)

/-- `sHom (W ⊗_A F) m ≅ ∫_a [W a, [F a, m]]`. -/
noncomputable def coendIsoAt : sHom (funTensor W F) m ≅ enrichedHom SSet.{v} W (homTo F m) :=
  ⟨cfwd W F m, cbwd W F m, cfwd_cbwd W F m, cbwd_cfwd W F m⟩

/-- The classical (Bousfield–Kan) homotopy colimit of a diagram of simplicial sets: the coend
`∫^a N(a/A)ᵒᵖ × F a`, representing homotopy coherent cocones.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
noncomputable def classicalHomotopyColimit (F : A ⥤ SSet.{v}) : ClassicalHomotopyColimit F where
  pt := funTensor (bousfieldKanColimitWeight A) F
  iso := NatIso.ofComponents (fun m ↦ coendIsoAt (bousfieldKanColimitWeight A) F m)
    fun {m m'} g ↦ by
      refine end_.hom_ext fun a ↦
        NatTrans.ext (funext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      refine (cfwd_π_app (bousfieldKanColimitWeight A) F m' a _).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (diag_whiskerLeft_π (W := bousfieldKanColimitWeight A)
          (Functor.whiskerLeft F.op ((sHomFunctor SSet.{v}).flip.map g)) a) c) _).symm
      refine Eq.trans ?_ (congrArg (fun t ↦ (eHomWhiskerLeft SSet.{v}
        ((bousfieldKanColimitWeight A).obj a)
          ((F.op.whiskerLeft ((sHomFunctor SSet.{v}).flip.map g)).app a)).app c t)
        (cfwd_π_app (bousfieldKanColimitWeight A) F m a x).symm)
      rfl

end Hocolim

section Models

/-- The cospan `Δ[0] → Δ[1] ← Δ[0]` of the two vertices `0`, `1` of `Δ[1]`. -/
noncomputable def vertexCospan : WalkingCospan ⥤ SSet.{0} :=
  cospan (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))

/-- The homotopy pullback of the two vertices of `Δ[1]` (the simplicial set of paths from `0`
to `1`): the classical homotopy limit `∫_a [N(A/a), F a]` of `Δ[0] → Δ[1] ← Δ[0]` in `SSet`,
representing homotopy coherent cones.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
noncomputable def homotopyPullbackVertices_prepWitness : ClassicalHomotopyLimit vertexCospan :=
  classicalHomotopyLimit vertexCospan

/-- The span `Δ[0] ← ∂Δ[1] → Δ[0]`. -/
noncomputable def boundarySpan : WalkingSpan ⥤ SSet.{0} :=
  span (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}))
    (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}))

/-- The homotopy pushout of `Δ[0] ← ∂Δ[1] → Δ[0]` (the unreduced suspension of `S⁰`, a model of
the circle): the classical homotopy colimit `∫^a N(a/A)ᵒᵖ × F a` in `SSet`, representing
homotopy coherent cocones.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
noncomputable def homotopyPushoutBoundary_prepWitness : ClassicalHomotopyColimit boundarySpan :=
  classicalHomotopyColimit boundarySpan

end Models

end CategoryTheory.SimplicialCategory.PrepWitness

namespace CategoryTheory.SimplicialCategory

section UniversalProperty

variable {M : Type u} [Category.{v} M] [SimplicialCategory M] {A : Type v} [SmallCategory A]

/-- The universal property of a classical homotopy colimit on vertices: every homotopy coherent
cocone `τ : N(−/A)ᵒᵖ ⇒ M(F−, m)` is the image under the representing isomorphism of exactly one
map `hocolim F ⟶ m`. Catches a definition that drops universality (a natural map
`M(pt, −) ⟶ hcCocones(F, −)`, i.e. a mere homotopy coherent cocone with nadir `pt`).
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
theorem ClassicalHomotopyColimit.existsUnique_desc {F : A ⥤ M} (c : ClassicalHomotopyColimit F)
    (m : M) (τ : bousfieldKanColimitWeight A ⟶ F.op ⋙ (sHomFunctor M).flip.obj m) :
    ∃! f : c.pt ⟶ m,
      homotopyCoherentCocones.vertexEquiv F m ((c.iso.hom.app m).app _ (homEquiv' c.pt m f)) =
        τ :=
  ((homEquiv' c.pt m).trans (((c.iso.app m).app (op ⦋0⦌)).toEquiv.trans
    (homotopyCoherentCocones.vertexEquiv F m))).bijective.existsUnique τ

/-- The universal property of a classical homotopy limit on vertices: every homotopy coherent
cone `τ : N(A/−) ⇒ M(m, F−)` is the image under the representing isomorphism of exactly one map
`m ⟶ holim F`. Catches a definition that drops universality.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
theorem ClassicalHomotopyLimit.existsUnique_lift {F : A ⥤ M} (c : ClassicalHomotopyLimit F)
    (m : M) (τ : bousfieldKanLimitWeight A ⟶ F ⋙ (sHomFunctor M).obj (op m)) :
    ∃! f : m ⟶ c.pt,
      homotopyCoherentCones.vertexEquiv F m ((c.iso.hom.app (op m)).app _ (homEquiv' m c.pt f)) =
        τ :=
  ((homEquiv' m c.pt).trans (((c.iso.app (op m)).app (op ⦋0⦌)).toEquiv.trans
    (homotopyCoherentCones.vertexEquiv F m))).bijective.existsUnique τ

end UniversalProperty

end CategoryTheory.SimplicialCategory

namespace CategoryTheory.SimplicialObject

/-- Agreement (A12 iii): the geometric realization of a simplicial object `X` of `N` (tensor
bifunctor `T`) is the weighted colimit of `X` with the Yoneda weight `Δ•`, i.e. the coend
`∫^{[k]} T(Δ[k], X_k)` of the bifunctor `([k], [l]) ↦ T(Δ[k], X_l)`.
Catalogue: ht-def-geometric-realization-4. -/
theorem realization_eq_coend_stdSimplex {N : Type*} [Category N] (T : SSet.{v} ⥤ N ⥤ N)
    (X : SimplicialObject N)
    [HasCoend (functorTensorProductDiagram T (unopUnop SimplexCategory ⋙ SSet.stdSimplex) X)] :
    SimplicialObject.realization T X =
        coend (functorTensorProductDiagram T (unopUnop SimplexCategory ⋙ SSet.stdSimplex) X) ∧
      ∀ k l : ℕ, ((functorTensorProductDiagram T (unopUnop SimplexCategory ⋙ SSet.stdSimplex)
        X).obj (op (op ⦋k⦌))).obj (op ⦋l⦌) = (T.obj Δ[k]).obj (X.obj (op ⦋l⦌)) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

end CategoryTheory.SimplicialObject

