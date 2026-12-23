import Canon.Geometry.Manifold.Bordism.Structured.Germy
import Canon.Geometry.Manifold.Bordism.Structured.Basic.Sanity

/-!
# Tests for the germy bordism category

The vertices are the bordisms with compact globular grid, with all germs between them as morphisms,
all invertible. The plane cut along lines parallel to both axes is one exactly when its horizontal
lines coincide, so some bordisms of `Bord_d^uple` with compact grid are left out, as is the strip
in the trash bin, whose grid is not compact. An edge remembers an embedding near the core, from the
first cut to the last, and more than its values on the core. Degenerate are the directions above the
one cut along, not those below it.
-/

namespace Manifold

namespace StructuredSite

namespace GermyTest

open CategoryTheory Limits Opposite Set Topology Simplicial
open scoped Manifold ContDiff
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity FEmb CutTest BordismTest

noncomputable section

variable {S : StructuredSite} {d : ℕ} {U U' : S.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-- The vertices of the value at `(U, ⟨l⟩, m)` are the bordisms with compact globular grid. -/
theorem nonempty_equiv_vertices (x : BordismIndex S d) :
    Nonempty (((germyBordism S d).obj x).obj (op ⦋0⦌) ≃
      { A : Bordism S x.1.1.unop x.1.2 x.2.unop // A.grid.IsCompact ∧ A.grid.IsGlobular }) :=
  ⟨nerveEquiv.trans
    { toFun := fun A => ⟨A.obj, A.property⟩
      invFun := fun A => ⟨A.1, A.2⟩ }⟩

/-- A vertex is its bordism: this identifies the vertices with the bordisms whose grid is compact
and globular. -/
theorem vertex_bordism (x : BordismIndex S d) :
    Function.Injective (fun s : ((germyBordism S d).obj x).obj (op ⦋0⦌) => (s.obj 0).obj) ∧
      range (fun s : ((germyBordism S d).obj x).obj (op ⦋0⦌) => (s.obj 0).obj) =
        {A : Bordism S x.1.1.unop x.1.2 x.2.unop | A.grid.IsCompact ∧ A.grid.IsGlobular} := by
  refine ⟨fun s t h => ComposableArrows.ext₀ (ObjectProperty.FullSubcategory.ext h), ?_⟩
  ext A
  exact ⟨fun ⟨s, hs⟩ => hs ▸ (s.obj 0).property, fun h => ⟨ComposableArrows.mk₀ ⟨A, h⟩, rfl⟩⟩

/-- The strip in the trash bin, cut along parallel lines, has a globular grid that is not compact,
so it is no vertex. -/
theorem exists_not_vertex :
    ∃ A : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋1⦌),
      A.grid.IsGlobular ∧ A ∉ range fun s : ((germyBordism manifolds 2).obj
        ((op pointCart, FinPointed.of 1), op fun _ => ⦋1⦌)).obj (op ⦋0⦌) => (s.obj 0).obj := by
  obtain ⟨C, hC⟩ := exists_stripGrid
  have hglob : C.IsGlobular := fun i j => by
    refine ⟨univ, isOpen_univ, subset_univ _, fun k hik n => ?_⟩
    obtain rfl : k = 1 := by fin_cases k <;> fin_cases i <;> simp_all
    rw [hC]
    exact ⟨rfl, rfl, rfl⟩
  have hnot : ¬ C.IsCompact := fun hc => by
    have hK := (hc (fun _ => 0) (fun _ => 1) fun _ => Fin.zero_le _).isCompact_preimage (K := univ)
      (isCompact_univ_iff.2 (inferInstanceAs (CompactSpace point)))
    rw [preimage_univ] at hK
    have hsub : ∀ t : ℝ, planePoint (1 / 2) t ∈ C.region (fun _ => 0) fun _ => 1 := by
      intro t
      refine mem_iInter.2 fun i => ?_
      rw [hC]
      change (stripLevels i 0 < planeCoord 0 _ ∨ planeCoord 0 _ = stripLevels i 0) ∧
        (planeCoord 0 _ < stripLevels i 1 ∨ planeCoord 0 _ = stripLevels i 1)
      rw [planeCoord_planePoint_zero]
      fin_cases i
      · change (((0 : ℕ) : ℝ) < 1 / 2 ∨ _) ∧ ((1 / 2 : ℝ) < ((1 : ℕ) : ℝ) ∨ _)
        exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
      · exact ⟨Or.inr rfl, Or.inr rfl⟩
    refine noncompact_univ ℝ ((congrArg IsCompact ?_).mp
      (hK.image ((continuous_planeCoord 1).comp continuous_subtype_val)))
    exact eq_univ_of_forall fun t => ⟨⟨_, hsub t⟩, trivial, planeCoord_planePoint_one _ t⟩
  let A : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋1⦌) :=
    ⟨planeMan, rfl, C.comap toPlane, fun _ => none, IsLocallyConstant.const _, fun j j' _ => by
      have : IsEmpty ↥((C.comap toPlane).region j j' \
          (fun _ : planeTrivial.Tot => (none : Option (Fin 1))) ⁻¹' {none}) := ⟨fun x => x.2.2 rfl⟩
      exact Continuous.isProperMap (f := fun x : ↥((C.comap toPlane).region j j' \
        (fun _ : planeTrivial.Tot => (none : Option (Fin 1))) ⁻¹' {none}) => planeTrivial.redProj x)
        continuous_of_discreteTopology⟩
  exact ⟨A, hglob.comap toPlane, fun ⟨s, hs⟩ => not_isCompact_comap_toPlane hnot
    (show A.grid.IsCompact from hs ▸ (s.obj 0).property.1)⟩

/-- The structure maps send the vertex of a bordism to the vertex of the bordism carried along. -/
theorem map_vertex {x y : BordismIndex S d} (φ : x ⟶ y)
    (s : ((germyBordism S d).obj x).obj (op ⦋0⦌)) :
    ((((germyBordism S d).map φ).app (op ⦋0⦌)) s |>.obj 0).obj =
      (s.obj 0).obj.transform φ.1.1.unop φ.1.2 φ.2.unop :=
  rfl

/-- The edges from one germy bordism to another are all germs between them, and are invertible. -/
theorem hom_full {A B : Bordism.Germy S U l m} :
    Function.Bijective (fun f : A ⟶ B => f.hom) ∧ ∀ f : A ⟶ B, IsIso f.hom :=
  ⟨⟨fun f g h => InducedCategory.hom_ext h, fun f => ⟨InducedCategory.homMk f, rfl⟩⟩,
    fun f => isIso_hom f.hom⟩

/-- The plane cut along lines parallel to both axes is a germy bordism exactly when the horizontal
lines coincide. -/
theorem boxBordism_germy_iff (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    ((boxBordism m c).grid.IsCompact ∧ (boxBordism m c).grid.IsGlobular) ↔ ∀ j, c 1 j = c 1 0 := by
  refine ⟨fun h => (isGlobular_boxGrid_iff m c).1 ?_, fun h =>
    ⟨isCompact_of_all_labelled _ fun _ => Option.some_ne_none _,
      ((isGlobular_boxGrid_iff m c).2 h).comap toPlane⟩⟩
  intro i j
  obtain ⟨N, hN, hsub, hagree⟩ := h.2 i j
  refine ⟨planeOf '' N,
    toPlane.isFiberwiseOpenEmbedding.openEmbedding_of_id.2.1.isOpenMap _ hN, ?_, fun k hk n => ?_⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := planeOf_surjective z
    exact ⟨x, hsub ⟨hz.1, mem_iInter₂.2 fun k hk => mem_iInter₂.1 hz.2 k hk⟩, rfl⟩
  · have key : ∀ s t : Set planePointFamily.Tot, planeOf ⁻¹' s ∩ N = planeOf ⁻¹' t ∩ N →
        s ∩ planeOf '' N = t ∩ planeOf '' N := fun s t e => by
      ext z
      constructor <;> rintro ⟨hz, x, hx, rfl⟩
      exacts [⟨((Set.ext_iff.1 e x).1 ⟨hz, hx⟩).1, x, hx, rfl⟩,
        ⟨((Set.ext_iff.1 e x).2 ⟨hz, hx⟩).1, x, hx, rfl⟩]
    exact ⟨key _ _ (hagree k hk n).1, key _ _ (hagree k hk n).2.1, key _ _ (hagree k hk n).2.2⟩

/-- There are germy bordisms, and bordisms with compact grid that are none. -/
theorem exists_germy_and_not :
    (∃ A : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋1⦌),
      A.grid.IsCompact ∧ A.grid.IsGlobular) ∧
    ∃ A : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋1⦌),
      A.grid.IsCompact ∧ ¬ A.grid.IsGlobular := by
  let c : Fin 2 → (Fin ((⦋1⦌ : SimplexCategory).len + 1) →o ℝ) := fun _ =>
    ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩
  let c₀ : Fin 2 → (Fin ((⦋1⦌ : SimplexCategory).len + 1) →o ℝ) := fun _ =>
    ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  refine ⟨⟨_, (boxBordism_germy_iff (fun _ => ⦋1⦌) c₀).2 fun _ => rfl⟩,
    boxBordism (fun _ => ⦋1⦌) c, isCompact_of_all_labelled _ fun _ => Option.some_ne_none _,
    fun h => ?_⟩
  have h' := (boxBordism_germy_iff (fun _ => ⦋1⦌) c).1
    ⟨isCompact_of_all_labelled _ fun _ => Option.some_ne_none _, h⟩ (Fin.last _)
  have h1 : ((1 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) := h'
  norm_num at h1

/-- A compact grid does not make a vertex: of the boxes on lines parallel to both axes exactly
those whose horizontal lines coincide are vertices. -/
theorem exists_compact_not_vertex :
    ∃ A : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋1⦌),
      A.grid.IsCompact ∧ A ∉ range fun s : ((germyBordism manifolds 2).obj
        ((op pointCart, FinPointed.of 1), op fun _ => ⦋1⦌)).obj (op ⦋0⦌) => (s.obj 0).obj := by
  obtain ⟨-, A, hc, hg⟩ := exists_germy_and_not
  exact ⟨A, hc, fun ⟨s, hs⟩ => hg (show A.grid.IsGlobular from hs ▸ (s.obj 0).property.2)⟩

/-- Globularity asks the higher directions to be degenerate: with one cut in direction `0` and
two in direction `1` some bordism with compact grid is no vertex. -/
theorem exists_compact_not_vertex_one_cut :
    ∃ A : Bordism manifolds (d := 2) pointCart 1 (fun i => if i = 0 then ⦋0⦌ else ⦋1⦌),
      A.grid.IsCompact ∧ A ∉ range fun s : ((germyBordism manifolds 2).obj
        ((op pointCart, FinPointed.of 1),
          op fun i => if i = 0 then ⦋0⦌ else ⦋1⦌)).obj (op ⦋0⦌) => (s.obj 0).obj := by
  let m : Multisimplex 2 := fun i => if i = 0 then ⦋0⦌ else ⦋1⦌
  let c : ∀ i, Fin ((m i).len + 1) →o ℝ := fun _ =>
    ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩
  refine ⟨boxBordism m c, isCompact_of_all_labelled _ fun _ => Option.some_ne_none _,
    fun ⟨s, hs⟩ => ?_⟩
  have hA : (boxBordism m c).grid.IsCompact ∧ (boxBordism m c).grid.IsGlobular :=
    hs ▸ (s.obj 0).property
  have h1 : ((1 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) := (boxBordism_germy_iff m c).1 hA (Fin.last _)
  norm_num at h1

/-- The core of the crossing of the axes is a single point. -/
theorem subsingleton_core_crossing :
    (boxBordism (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).core.Subsingleton := by
  intro x hx y hy
  have key : ∀ z ∈ (boxBordism (fun _ => ⦋0⦌) fun _ =>
      ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).core, ∀ i, planeCoord i (planeOf z) = 0 := by
    intro z hz i
    obtain ⟨hge, hle⟩ := mem_iInter.1 hz.1 i
    have hge' : 0 < planeCoord i (planeOf z) ∨ planeCoord i (planeOf z) = 0 := hge
    have hle' : planeCoord i (planeOf z) < 0 ∨ planeCoord i (planeOf z) = 0 := hle
    rcases hge' with h | h
    · rcases hle' with h' | h'
      · exact absurd h (not_lt.2 h'.le)
      · exact h'
    · exact h
  refine planeOf_injective ?_
  rw [← planePoint_planeCoord (planeOf x), ← planePoint_planeCoord (planeOf y), key x hx 0,
    key x hx 1, key y hy 0, key y hy 1]

/-- An edge is more than a map of cores: where the cores are single points there are still
different edges with the same end points, such as the germs of the identity and of the dilation
at the crossing of the axes. -/
theorem exists_edges_ne_of_subsingleton_core :
    ∃ s t : ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1),
        op fun _ => ⦋0⦌)).obj (op ⦋1⦌), s ≠ t ∧
      (s.obj 0).obj.core.Subsingleton ∧ (s.obj 1).obj.core.Subsingleton ∧
      ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
          (SimplexCategory.δ (0 : Fin 2)).op s =
        ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
          (SimplexCategory.δ (0 : Fin 2)).op t ∧
      ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
          (SimplexCategory.δ (1 : Fin 2)).op s =
        ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
          (SimplexCategory.δ (1 : Fin 2)).op t := by
  obtain ⟨f, hf⟩ := exists_hom_ne_id
  let A : Bordism.Germy manifolds pointCart 1 (fun _ : Fin 2 => ⦋0⦌) :=
    ⟨_, (boxBordism_germy_iff (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).2
      fun _ => rfl⟩
  refine ⟨ComposableArrows.mk₁ (InducedCategory.homMk f : A ⟶ A), ComposableArrows.mk₁ (𝟙 A),
    fun e => hf ?_, subsingleton_core_crossing, subsingleton_core_crossing,
    ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩
  exact congrArg (fun k : A ⟶ A => k.hom)
    (eq_of_heq (Functor.hcongr_hom e (homOfLE (show (0 : Fin 2) ≤ 1 by decide))))

/-- The germ of the dilation is a nondegenerate edge: the germy bordisms come with their germs. -/
theorem exists_edge_not_degenerate :
    ∃ x : ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1),
        op fun _ => ⦋0⦌)).obj (op ⦋1⦌),
      x ∉ range (((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1),
        op fun _ => ⦋0⦌)).map (SimplexCategory.σ 0).op) := by
  obtain ⟨f, hf⟩ := exists_hom_ne_id
  let A : Bordism.Germy manifolds pointCart 1 (fun _ : Fin 2 => ⦋0⦌) :=
    ⟨_, (boxBordism_germy_iff (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).2
      fun _ => rfl⟩
  refine ⟨ComposableArrows.mk₁ (InducedCategory.homMk f : A ⟶ A), ?_⟩
  rintro ⟨y, hy⟩
  refine hf ?_
  obtain ⟨e, he⟩ := exists_eqToHom_of_degenerate
    (F := (SimplexCategory.toCat.map (SimplexCategory.σ (n := 0) 0)).toFunctor) hy
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  have h1 : (InducedCategory.homMk f : A ⟶ A) = 𝟙 A := he.trans (eqToHom_refl _ e)
  exact congrArg (fun k : A ⟶ A => k.hom) h1

/-- Two spans give one morphism of germy bordisms exactly when they agree on an open part
reaching the core; in particular a span and its restriction around the core give one. -/
theorem homMk_eq_iff {A B : Bordism.Germy S U l m} (s t : Bordism.Span A.obj B.obj) :
    (InducedCategory.homMk (Bordism.Germ.mk s) : A ⟶ B) = InducedCategory.homMk (Bordism.Germ.mk t) ↔
      ∃ (K : S.Obj) (h : K ⟶ s.obj) (h' : K ⟶ t.obj), IsStructuredOpenEmbedding S.reduction h ∧
        h ≫ s.left = h' ≫ t.left ∧ h ≫ s.right = h' ≫ t.right ∧
        A.obj.core ⊆ range (S.reduction.map (h ≫ s.left)) :=
  ⟨fun h => (germ_eq_iff s t).1 (congrArg (fun k : A ⟶ B => k.hom) h),
    fun h => InducedCategory.hom_ext ((germ_eq_iff s t).2 h)⟩

/-- In a germy bordism the identity of the plane and its restriction to a half plane around the
crossing of the axes are different spans giving one morphism. -/
theorem exists_spans_one_morphism :
    ∃ (A : Bordism.Germy manifolds pointCart 1 (fun _ : Fin 2 => ⦋0⦌))
      (s t : Bordism.Span A.obj A.obj),
      range (manifolds.reduction.map s.left) ≠ range (manifolds.reduction.map t.left) ∧
        (InducedCategory.homMk (Bordism.Germ.mk s) : A ⟶ A) =
          InducedCategory.homMk (Bordism.Germ.mk t) := by
  obtain ⟨s, t, hne, he⟩ := exists_spans_same_germ
  exact ⟨⟨_, (boxBordism_germy_iff (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).2
    fun _ => rfl⟩, s, t, hne, InducedCategory.hom_ext he⟩

/-- Every edge is invertible: the value is the nerve of a groupoid. -/
theorem edge_isIso (x : BordismIndex S d) (s : ((germyBordism S d).obj x).obj (op ⦋1⦌)) :
    IsIso (ComposableArrows.hom (s : ComposableArrows _ 1)) := by
  have := isIso_hom (ComposableArrows.hom (s : ComposableArrows _ 1)).hom
  exact ⟨InducedCategory.homMk (inv (ComposableArrows.hom (s : ComposableArrows _ 1)).hom),
    InducedCategory.hom_ext (IsIso.hom_inv_id _), InducedCategory.hom_ext (IsIso.inv_hom_id _)⟩

/-- An edge is a germ: the spans of two edges give one edge exactly when they agree on an open
part reaching the core. -/
theorem edge_eq_iff {A B : Bordism.Germy S U l m} (s t : Bordism.Span A.obj B.obj) :
    (ComposableArrows.mk₁ (InducedCategory.homMk (Bordism.Germ.mk s) : A ⟶ B) :
        ((germyBordism S d).obj ((op U, FinPointed.of l), op m)).obj (op ⦋1⦌)) =
      ComposableArrows.mk₁ (InducedCategory.homMk (Bordism.Germ.mk t) : A ⟶ B) ↔
      ∃ (K : S.Obj) (h : K ⟶ s.obj) (h' : K ⟶ t.obj), IsStructuredOpenEmbedding S.reduction h ∧
        h ≫ s.left = h' ≫ t.left ∧ h ≫ s.right = h' ≫ t.right ∧
        A.obj.core ⊆ range (S.reduction.map (h ≫ s.left)) := by
  refine Iff.trans ⟨fun e => ?_, fun e => congrArg ComposableArrows.mk₁ e⟩ (homMk_eq_iff s t)
  exact eq_of_heq (Functor.hcongr_hom e (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

/-- The long face of a triangle is the composite by pullback of its spans. -/
theorem face_comp {A B C : Bordism.Germy S U l m} (s : Bordism.Span A.obj B.obj)
    (t : Bordism.Span B.obj C.obj) :
    ((germyBordism S d).obj ((op U, FinPointed.of l), op m)).map (SimplexCategory.δ (1 : Fin 3)).op
        (ComposableArrows.mk₂ (InducedCategory.homMk (Bordism.Germ.mk s) : A ⟶ B)
          (InducedCategory.homMk (Bordism.Germ.mk t) : B ⟶ C)) =
      ComposableArrows.mk₁ (InducedCategory.homMk (Bordism.Germ.mk (s.comp t)) : A ⟶ C) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The vertical stretch of the plane by a factor that is `1` for `x ≤ 1`. -/
def stretchHom (l : ℝ) : planeMan ⟶ planeMan :=
  (⟨fun z => planePoint (planeCoord 0 z)
      (Real.exp (l * expNegInvGlue (planeCoord 0 z - 1)) * planeCoord 1 z),
    contMDiff_planePoint_comp (contMDiff_planeCoord 0)
      (((Real.contDiff_exp.comp ((contDiff_const (c := l)).mul (expNegInvGlue.contDiff.comp
        (contDiff_id.sub contDiff_const)))).contMDiff.comp (contMDiff_planeCoord 0)).mul
        (contMDiff_planeCoord 1))⟩ :
    C^∞⟮𝓡 2, planeMan; 𝓡 2, planeMan⟯)

/-- The stretches keep `x` and scale `y`. -/
theorem planeCoord_stretchHom (l : ℝ) (z : planeMan) :
    planeCoord 0 (stretchHom l z) = planeCoord 0 z ∧
      planeCoord 1 (stretchHom l z) =
        Real.exp (l * expNegInvGlue (planeCoord 0 z - 1)) * planeCoord 1 z :=
  ⟨planeCoord_planePoint_zero _ _, planeCoord_planePoint_one _ _⟩

/-- The stretches by opposite exponents are inverse. -/
theorem stretchHom_comp_neg (l : ℝ) : stretchHom l ≫ stretchHom (-l) = 𝟙 planeMan := by
  refine ContMDiffMap.ext fun z => ?_
  change planePoint (planeCoord 0 (stretchHom l z))
    (Real.exp (-l * expNegInvGlue (planeCoord 0 (stretchHom l z) - 1)) *
      planeCoord 1 (stretchHom l z)) = z
  rw [(planeCoord_stretchHom l z).1, (planeCoord_stretchHom l z).2, ← mul_assoc, ← Real.exp_add,
    ← add_mul, neg_add_cancel, zero_mul, Real.exp_zero, one_mul]
  exact planePoint_planeCoord z

/-- The stretch on the trivial family of the plane. -/
def stretchTotal : planeTrivial.total ⟶ planeTrivial.total :=
  prod.map (manifolds.embedding.map (stretchHom 1)) (𝟙 _)

/-- On points of the plane it is the stretch. -/
theorem planeOf_stretchTotal (x : planeTrivial.Tot) :
    planeOf (manifolds.reduction.map stretchTotal x) = stretchHom 1 (planeOf x) :=
  congrArg (fun k : planeTrivial.total ⟶ manifolds.embedding.obj planeMan =>
      manifolds.reduction.map k x)
    (prod.map_fst (manifolds.embedding.map (stretchHom 1)) (𝟙 pointCart.obj))

/-- The stretch moves no point with `x < 1`. -/
theorem halfIncl_comp_stretchTotal : halfIncl.total ≫ stretchTotal = halfIncl.total := by
  have hsub : subIncl planeMan leftHalf ≫ stretchHom 1 = subIncl planeMan leftHalf := by
    refine ContMDiffMap.ext fun p => ?_
    change planePoint (planeCoord 0 (subIncl planeMan leftHalf p)) _ = _
    have hp : planeCoord 0 (subIncl planeMan leftHalf p) < 1 :=
      (subDiffeo planeMan leftHalf p).2
    rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, Real.exp_zero, one_mul]
    exact planePoint_planeCoord _
  change prod.map (manifolds.embedding.map (subIncl planeMan leftHalf)) (𝟙 pointCart.obj) ≫
    prod.map (manifolds.embedding.map (stretchHom 1)) (𝟙 pointCart.obj) =
      prod.map (manifolds.embedding.map (subIncl planeMan leftHalf)) (𝟙 pointCart.obj)
  rw [prod.map_map, ← Functor.map_comp, hsub, Category.comp_id]

/-- The stretch keeps every point on its side of the lines cut along, if the horizontal ones are
all at `y = 0`. -/
theorem stretchTotal_side {m : Multisimplex 2} (c : ∀ i, Fin ((m i).len + 1) →o ℝ)
    (hc : ∀ j, c 1 j = 0) (x : planeTrivial.Tot) (i : Fin 2) (j : Fin ((m i).len + 1)) :
    (planeCoord i (planeOf x) < c i j ↔
        planeCoord i (planeOf (manifolds.reduction.map stretchTotal x)) < c i j) ∧
      (planeCoord i (planeOf x) = c i j ↔
        planeCoord i (planeOf (manifolds.reduction.map stretchTotal x)) = c i j) ∧
      (c i j < planeCoord i (planeOf x) ↔
        c i j < planeCoord i (planeOf (manifolds.reduction.map stretchTotal x))) := by
  rw [planeOf_stretchTotal]
  match i, j with
  | 0, j =>
    rw [(planeCoord_stretchHom 1 _).1]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | 1, j =>
    have hpos := Real.exp_pos (1 * expNegInvGlue (planeCoord 0 (planeOf x) - 1))
    rw [(planeCoord_stretchHom 1 _).2, hc j, mul_eq_zero_iff_left hpos.ne',
      mul_pos_iff_of_pos_left hpos, ← not_le, ← not_le, mul_nonneg_iff_of_pos_left hpos]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The stretch as a span of the plane cut along lines parallel to both axes, the horizontal ones
all at `y = 0`. -/
def stretchSpan (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (hc : ∀ j, c 1 j = 0) :
    Bordism.Span (boxBordism m c) (boxBordism m c) :=
  have hinv : stretchHom (-1) ≫ stretchHom 1 = 𝟙 planeMan := by
    simpa only [neg_neg] using stretchHom_comp_neg (-1)
  { obj := (boxBordism m c).total
    left := 𝟙 _
    right := stretchTotal
    openEmbedding_left := openEmbedding_id _
    openEmbedding_right := by
      have : IsIso (stretchHom 1) := ⟨⟨stretchHom (-1), stretchHom_comp_neg 1, hinv⟩⟩
      have : IsIso (manifolds.embedding.map (stretchHom 1)) := Functor.map_isIso _ _
      exact @isStructuredOpenEmbedding_of_iso _ _ manifolds.reduction _ _ stretchTotal
        (inferInstanceAs (IsIso (prod.map (manifolds.embedding.map (stretchHom 1))
          (𝟙 pointCart.obj))))
    over_base := isTerminalPoint.hom_ext _ _
    lt_eq := fun i j => Set.ext fun x => by
      rw [mem_preimage, map_id_apply]
      exact (stretchTotal_side c hc x i j).1
    eq_eq := fun i j => Set.ext fun x => by
      rw [mem_preimage, map_id_apply]
      exact (stretchTotal_side c hc x i j).2.1
    gt_eq := fun i j => Set.ext fun x => by
      rw [mem_preimage, map_id_apply]
      exact (stretchTotal_side c hc x i j).2.2
    partition_eq := fun _ => rfl
    core_left := fun x _ => ⟨x, map_id_apply x⟩
    core_right := fun x _ => by
      obtain ⟨y, hy⟩ := planeOf_surjective (stretchHom (-1) (planeOf x))
      refine ⟨y, planeOf_injective ((planeOf_stretchTotal y).trans ?_)⟩
      rw [hy]
      exact congrArg (fun k : planeMan ⟶ planeMan => k (planeOf x)) hinv }

/-- Two embeddings that agree near the core but send some other point to different places give
one edge: at the crossing of the axes the identity and a stretch that moves only points with
`x > 1`. -/
theorem exists_embeddings_one_edge :
    ∃ (A : Bordism.Germy manifolds pointCart 1 (fun _ : Fin 2 => ⦋0⦌))
      (s t : Bordism.Span A.obj A.obj), ∃ x y,
      manifolds.reduction.map s.left x = manifolds.reduction.map t.left y ∧
        manifolds.reduction.map s.right x ≠ manifolds.reduction.map t.right y ∧
        (ComposableArrows.mk₁ (InducedCategory.homMk (Bordism.Germ.mk s) : A ⟶ A) :
          ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1),
            op fun _ : Fin 2 => ⦋0⦌)).obj (op ⦋1⦌)) =
          ComposableArrows.mk₁ (InducedCategory.homMk (Bordism.Germ.mk t) : A ⟶ A) := by
  let A : Bordism.Germy manifolds pointCart 1 (fun _ : Fin 2 => ⦋0⦌) :=
    ⟨_, (boxBordism_germy_iff (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).2
      fun _ => rfl⟩
  obtain ⟨x₀, hx₀⟩ := planeOf_surjective (planePoint 2 1)
  refine ⟨A, Bordism.Span.refl A.obj, stretchSpan _ _ fun _ => rfl, x₀, x₀, rfl, fun h => ?_, ?_⟩
  · have e := congrArg (fun p => planeCoord 1 (planeOf p))
      ((map_id_apply x₀).symm.trans h)
    change planeCoord 1 (planeOf x₀) =
      planeCoord 1 (planeOf (manifolds.reduction.map stretchTotal x₀)) at e
    replace e := e.trans
      ((congrArg (planeCoord 1) (planeOf_stretchTotal x₀)).trans (planeCoord_stretchHom 1 _).2)
    rw [hx₀, planeCoord_planePoint_zero, planeCoord_planePoint_one, mul_one, one_mul] at e
    have hg : 0 < expNegInvGlue ((2 : ℝ) - 1) := expNegInvGlue.pos_of_pos (by norm_num)
    linarith [Real.one_lt_exp_iff.2 hg]
  · let k : (FEmb.trivial manifolds (d := 2) (subObj planeMan leftHalf) rfl pointCart).total ⟶
        A.obj.total := halfIncl.total
    refine (edge_eq_iff _ _).2 ⟨_, k, k, halfIncl.isFiberwiseOpenEmbedding.openEmbedding_of_id,
      rfl, (Category.comp_id k).trans halfIncl_comp_stretchTotal.symm, ?_⟩
    rw [show k ≫ (Bordism.Span.refl A.obj).left = k from Category.comp_id k]
    intro x hx
    refine (mem_range_halfIncl x).2 ?_
    rcases (mem_iInter.1 hx.1 0).2 with h | h
    · exact lt_trans (show planeCoord 0 (planeOf x) < 0 from h) one_pos
    · exact (show planeCoord 0 (planeOf x) = 0 from h).trans_lt one_pos

/-- The core reaches from the first to the last cut: on the plane cut along `x = 0`, `x = 2` and
`y = 0` the identity and the stretch agree on the open half plane `x < 1` around the first cut, but
they give two edges. -/
theorem exists_edges_ne_of_agree_first_cut :
    let m : Multisimplex 2 := fun i => if i = 0 then ⦋1⦌ else ⦋0⦌
    ∃ (A : Bordism.Germy manifolds pointCart 1 m) (s t : Bordism.Span A.obj A.obj)
      (K : manifolds.Obj) (h : K ⟶ s.obj) (h' : K ⟶ t.obj),
      IsStructuredOpenEmbedding manifolds.reduction h ∧
        h ≫ s.left = h' ≫ t.left ∧ h ≫ s.right = h' ≫ t.right ∧
        A.obj.grid.region (fun _ => 0) (fun _ => 0) ⊆
          range (manifolds.reduction.map (h ≫ s.left)) ∧
        (ComposableArrows.mk₁ (InducedCategory.homMk (Bordism.Germ.mk s) : A ⟶ A) :
          ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op m)).obj (op ⦋1⦌)) ≠
          ComposableArrows.mk₁ (InducedCategory.homMk (Bordism.Germ.mk t) : A ⟶ A) := by
  intro m
  let c : ∀ i, Fin ((m i).len + 1) →o ℝ := fun _ =>
    ⟨fun j => 2 * ((j : ℕ) : ℝ),
      fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) two_pos.le⟩
  have hc : ∀ j, c 1 j = 0 := fun j => by
    have hj : (j : ℕ) < 0 + 1 := j.2
    change 2 * ((j : ℕ) : ℝ) = 0
    rw [Nat.lt_one_iff.1 hj, Nat.cast_zero, mul_zero]
  let A : Bordism.Germy manifolds pointCart 1 m :=
    ⟨boxBordism m c, (boxBordism_germy_iff m c).2 fun j => (hc j).trans (hc 0).symm⟩
  let k : (FEmb.trivial manifolds (d := 2) (subObj planeMan leftHalf) rfl pointCart).total ⟶
      A.obj.total := halfIncl.total
  refine ⟨A, Bordism.Span.refl A.obj, stretchSpan m c hc, _, k, k,
    halfIncl.isFiberwiseOpenEmbedding.openEmbedding_of_id, rfl,
    (Category.comp_id k).trans halfIncl_comp_stretchTotal.symm, fun x hx => ?_, fun e => ?_⟩
  · rw [show k ≫ (Bordism.Span.refl A.obj).left = k from Category.comp_id k]
    refine (mem_range_halfIncl x).2 ?_
    have h0 : c 0 0 = 0 := mul_eq_zero_of_right 2 Nat.cast_zero
    rcases (mem_iInter.1 hx 0).2 with h | h
    · exact lt_trans (h0 ▸ show planeCoord 0 (planeOf x) < c 0 0 from h) one_pos
    · exact (h0 ▸ show planeCoord 0 (planeOf x) = c 0 0 from h).trans_lt one_pos
  · obtain ⟨K, q, q', hq, hl, hr, hcore⟩ := (edge_eq_iff _ _).1 e
    have hfix : q ≫ stretchTotal = q :=
      (congrArg (· ≫ stretchTotal)
        ((Category.comp_id q).symm.trans (hl.trans (Category.comp_id q')))).trans
          (hr.symm.trans (Category.comp_id q))
    have hopen : IsOpen (planeOf '' range (manifolds.reduction.map q)) :=
      toPlane.isFiberwiseOpenEmbedding.openEmbedding_of_id.2.1.isOpenMap _ hq.2.1.isOpen_range
    have hmem : planePoint 2 0 ∈ planeOf '' range (manifolds.reduction.map q) := by
      obtain ⟨x₀, hx₀⟩ := planeOf_surjective (planePoint 2 0)
      have hx₀' : x₀ ∈ A.obj.core := by
        refine ⟨mem_iInter.2 fun i => ?_, fun h => Option.some_ne_none _ h⟩
        change (c i 0 < planeCoord i (planeOf x₀) ∨ planeCoord i (planeOf x₀) = c i 0) ∧
          (planeCoord i (planeOf x₀) < c i (Fin.last _) ∨
            planeCoord i (planeOf x₀) = c i (Fin.last _))
        rw [hx₀]
        match i with
        | 0 =>
          rw [planeCoord_planePoint_zero]
          exact ⟨Or.inl ((mul_eq_zero_of_right 2 Nat.cast_zero).trans_lt two_pos),
            Or.inr (by change (2 : ℝ) = 2 * ((1 : ℕ) : ℝ); norm_num)⟩
        | 1 =>
          rw [planeCoord_planePoint_one]
          exact ⟨Or.inr (hc 0).symm, Or.inr (hc _).symm⟩
      obtain ⟨p, hp⟩ := hcore hx₀'
      refine ⟨x₀, ⟨p, ?_⟩, hx₀⟩
      rw [← hp]
      exact congrArg (fun f : K ⟶ A.obj.total => manifolds.reduction.map f p)
        (Category.comp_id q).symm
    have hcont : Continuous fun t : ℝ => planePoint 2 t :=
      (contMDiff_planePoint_comp (M := line) contMDiff_const contMDiff_lineCoord).continuous.comp
        contMDiff_linePoint.continuous |>.congr fun t => by
          rw [Function.comp_apply, lineCoord_linePoint]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hcont) 0 hmem
    obtain ⟨y, ⟨p, hp⟩, hy⟩ : planePoint 2 (ε / 2) ∈ planeOf '' range (manifolds.reduction.map q) :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have hy' : manifolds.reduction.map stretchTotal y = y := by
      rw [← hp]
      exact (map_comp_apply q stretchTotal p).symm.trans
        (congrArg (fun f : K ⟶ A.obj.total => manifolds.reduction.map f p) hfix)
    have e' := (congrArg (fun z => planeCoord 1 (planeOf z)) hy').symm.trans
      ((congrArg (planeCoord 1) (planeOf_stretchTotal y)).trans (planeCoord_stretchHom 1 _).2)
    change planeCoord 1 (planeOf y) = _ at e'
    rw [hy, planeCoord_planePoint_zero, planeCoord_planePoint_one, one_mul] at e'
    have hg : 0 < expNegInvGlue ((2 : ℝ) - 1) := expNegInvGlue.pos_of_pos (by norm_num)
    linarith [mul_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hg)) (half_pos hε)]

/-- Two different edges can have the same end points. -/
theorem exists_parallel_edges_ne :
    ∃ s t : ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1),
        op fun _ => ⦋0⦌)).obj (op ⦋1⦌), s ≠ t ∧
      ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
          (SimplexCategory.δ (0 : Fin 2)).op s =
        ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
          (SimplexCategory.δ (0 : Fin 2)).op t ∧
      ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
          (SimplexCategory.δ (1 : Fin 2)).op s =
        ((germyBordism manifolds 2).obj ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
          (SimplexCategory.δ (1 : Fin 2)).op t := by
  obtain ⟨f, hf⟩ := exists_hom_ne_id
  let A : Bordism.Germy manifolds pointCart 1 (fun _ : Fin 2 => ⦋0⦌) :=
    ⟨_, (boxBordism_germy_iff (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).2
      fun _ => rfl⟩
  refine ⟨ComposableArrows.mk₁ (InducedCategory.homMk f : A ⟶ A), ComposableArrows.mk₁ (𝟙 A),
    fun e => hf ?_, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩
  exact congrArg (fun k : A ⟶ A => k.hom)
    (eq_of_heq (Functor.hcongr_hom e (homOfLE (show (0 : Fin 2) ≤ 1 by decide))))

/-- The structure maps act as those of `Bord_d^uple`, on bordisms and on germs. -/
theorem map_eq (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    {A B : Bordism.Germy S U l m} (φ : A ⟶ B) :
    ((Bordism.germyTransformFunctor g F f).obj A).obj = A.obj.transform g F f ∧
      ((Bordism.germyTransformFunctor g F f).map φ).hom =
        (Bordism.transformFunctor g F f).map φ.hom ∧
      (germyBordism S d).map (X := ((op U, FinPointed.of l), op m))
          (Y := ((op U', FinPointed.of l'), op m')) ((g.op, F), f.op) =
        nerveMap (Bordism.germyTransformFunctor g F f) :=
  ⟨rfl, rfl, rfl⟩

end

end GermyTest

end StructuredSite

end Manifold
