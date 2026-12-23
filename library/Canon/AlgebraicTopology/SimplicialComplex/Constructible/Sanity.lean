import Canon.AlgebraicTopology.SimplicialComplex.Constructible
import Canon.Lemmas.ComplementaryLemmas.SConstructible.Abelian
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Topology.PiecewiseLinear.SimplicialManifold
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Topology.Sheaves.Skyscraper

universe w

open CategoryTheory Limits TopologicalSpace Opposite

namespace AbstractSimplicialComplex.Sanity

/-- The empty simplicial complex (no vertices, no faces). -/
abbrev emptyComplex : AbstractSimplicialComplex Empty := ⊤

/-- The edge: the full simplex on two vertices. -/
abbrev edge : AbstractSimplicialComplex (Fin 2) := ⊤

/-- The point: the full simplex on one vertex. -/
abbrev point : AbstractSimplicialComplex Unit := ⊤

/-- No finite set of vertices is a face of the empty complex. -/
lemma not_mem_emptyComplex (σ : Finset Empty) : σ ∉ emptyComplex := fun hσ => by
  obtain ⟨x, -⟩ := (emptyComplex.isRelLowerSet_faces (show σ ∈ emptyComplex.faces from hσ)).1
  exact x.elim

variable {ι : Type} (K : AbstractSimplicialComplex ι) (k : Type) [Field k]

/-- Open simplices of distinct finite sets of vertices are disjoint (source §1.1); false for
closed simplices. -/
theorem disjoint_openSimplex (σ τ : Finset ι) (h : σ ≠ τ) :
    Disjoint (openSimplex σ) (openSimplex τ) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ σ ↔ p ∈ τ) := by
    by_contra hc
    push Not at hc
    exact h (Finset.ext hc)
  by_cases hpσ : p ∈ σ
  · exact (hx.2.1 p hpσ).ne' (hy.1 p fun h' => hp ⟨fun _ => h', fun _ => hpσ⟩)
  · exact (hy.2.1 p (by tauto)).ne' (hx.1 p hpσ)

/-- The vertex point `δ_p` lies in `|S|` (in the open simplex of the face `{p}`). -/
theorem single_mem_polyhedron [DecidableEq ι] (p : ι) :
    (Pi.single p 1 : ι → ℝ) ∈ Set.range (Subtype.val : K.polyhedron → ι → ℝ) := by
  refine ⟨⟨Pi.single p 1, {p}, K.singleton_mem p, fun q hq => ?_, fun q hq => ?_, ?_⟩, rfl⟩
  · rw [Finset.mem_singleton] at hq
    exact Pi.single_eq_of_ne hq 1
  · rw [Finset.mem_singleton.mp hq, Pi.single_eq_same]
    exact one_pos
  · rw [Finset.sum_singleton, Pi.single_eq_same]

/-- A point with a negative coordinate is not in `|S|`. -/
theorem not_mem_polyhedron_of_neg (x : ι → ℝ) (p : ι) (hp : x p < 0) :
    x ∉ Set.range (Subtype.val : K.polyhedron → ι → ℝ) := by
  rintro ⟨y, hy⟩
  obtain ⟨σ, -, h0, hpos, -⟩ := y.2
  rw [← hy] at hp
  by_cases hpσ : p ∈ σ
  · exact (hpos p hpσ).not_gt hp
  · exact hp.ne (h0 p hpσ)

/-- The midpoint of the edge lies in its realization: `|S|` is not just the vertex set. -/
theorem midpoint_mem_polyhedron_edge :
    (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ Set.range (Subtype.val : edge.polyhedron → Fin 2 → ℝ) :=
  ⟨⟨_, Finset.univ, Finset.univ_nonempty, fun p hp => absurd (Finset.mem_univ p) hp,
    fun _ _ => one_half_pos, by norm_num⟩, rfl⟩

/-- The collapse of the edge onto the point is a simplicial map, although it is not injective on
the edge: degenerate simplicial maps are allowed. -/
theorem collapse_isSimplicialMap :
    Nonempty (SimplicialMap edge point) :=
  ⟨⟨fun _ => (), fun σ hσ => by
    change (σ.image fun _ => ()).Nonempty
    exact Finset.image_nonempty.mpr (edge.isRelLowerSet_faces (show σ ∈ edge.faces from hσ)).1⟩⟩

/-- The identity of `Fin 2` is not a simplicial map from the edge to the complex `⊥` whose only
faces are the two vertices: the edge would have to map onto a face. -/
theorem not_simplicialMap_id_edge_bot :
    ¬ ∃ g : SimplicialMap edge (⊥ : AbstractSimplicialComplex (Fin 2)), g.toFun = id := by
  rintro ⟨g, hg⟩
  obtain ⟨v, hv⟩ := g.image_mem Finset.univ Finset.univ_nonempty
  rw [hg, Finset.image_id] at hv
  have h := congrArg Finset.card hv
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h
  exact absurd h (by decide)

/-- The face condition `SimplicialMap.image_mem` is the qt component's
`PreAbstractSimplicialComplex.IsCombinatorialMap` (catalogue
qt-def-combinatorial-and-simplicial-maps): the two predicates agree definitionally. -/
theorem imageMem_iff_isCombinatorialMap {κ : Type} [DecidableEq κ]
    (L : AbstractSimplicialComplex κ) :
    ∀ f : ι → κ, (∀ σ ∈ K, σ.image f ∈ L) ↔
      K.IsCombinatorialMap L.toPreAbstractSimplicialComplex f :=
  fun _ => Iff.rfl

/-- The realization of the identity simplicial map is the identity of `|S|`. -/
theorem realize_id [DecidableEq ι] (x : K.polyhedron) :
    (⟨id, fun σ hσ => by rwa [Finset.image_id]⟩ : SimplicialMap K K).realize x = x := by
  apply Subtype.ext
  funext q
  simp only [SimplicialMap.realize, ContinuousMap.coe_mk, Set.preimage_id, finsum_mem_singleton]

/-- The fold of the 2-simplex on `Fin 3` onto the edge, `0, 1 ↦ 0` and `2 ↦ 1`. -/
def fold : SimplicialMap (⊤ : AbstractSimplicialComplex (Fin 3)) edge :=
  ⟨![0, 0, 1], fun _ hσ => Finset.image_nonempty.mpr hσ⟩

/-- The realization of the (non-injective) fold adds the coordinates of the collapsed vertices:
`|fold|(x)(0) = x(0) + x(1)`. -/
theorem realize_fold (x : (⊤ : AbstractSimplicialComplex (Fin 3)).polyhedron) :
    (fold.realize x).1 0 = x.1 0 + x.1 1 := by
  have h : fold.toFun ⁻¹' {0} = ({0, 1} : Set (Fin 3)) := by
    ext i
    fin_cases i <;> simp only [fold, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
      <;> decide
  change ∑ᶠ p ∈ fold.toFun ⁻¹' {0}, x.1 p = _
  rw [h, finsum_mem_pair (by decide)]

/-- `Mod(S)` is an abelian category. -/
theorem sheaves_abelian : Nonempty (Abelian (K.Sheaves k)) := ⟨inferInstance⟩

/-- On the realization of the empty complex (the empty space) every sheaf is zero. -/
theorem isZero_sheaves_emptyComplex (F : emptyComplex.Sheaves k) : IsZero F := by
  have hU (U : Opens emptyComplex.polyhedron) : U = ⊥ := by
    ext x
    obtain ⟨σ, hσ, -⟩ := x.2
    exact absurd hσ (not_mem_emptyComplex σ)
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  ext U : 2
  exact (F.isTerminalOfEqEmpty (hU U.unop)).hom_ext _ _

/-- The open simplices `|σ|`, `|τ|` of distinct faces, included in `|S|` by `simplexIncl`, are
disjoint (source §1.1). False for closed simplices: on the edge, the vertex `δ₀` lies in the closed
simplex of `{0}` and of `{0, 1}`. -/
theorem disjoint_range_simplexIncl (σ τ : Finset ι) (h : σ ≠ τ) :
    Disjoint (Set.range (K.simplexIncl σ)) (Set.range (K.simplexIncl τ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x, hx⟩, rfl⟩ ⟨⟨y, hy⟩, hxy⟩
  change y = x at hxy
  subst hxy
  obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ σ ↔ p ∈ τ) := by
    by_contra hc
    push Not at hc
    exact h (Finset.ext hc)
  by_cases hpσ : p ∈ σ
  · exact (hx.2.1 p hpσ).ne' (hy.1 p fun h' => hp ⟨fun _ => h', fun _ => hpσ⟩)
  · exact (hy.2.1 p (by tauto)).ne' (hx.1 p hpσ)

/-- The constant sheaf with any value `V` on `|S|` is S-constructible. -/
theorem sConstructible_constantSheaf (V : ModuleCat.{0} k) :
    K.sConstructible k
      ((constantSheaf (Opens.grothendieckTopology K.polyhedron) (ModuleCat.{0} k)).obj V) := by
  intro σ _
  let adj := (constantSheafAdj (Opens.grothendieckTopology K.polyhedron) (ModuleCat.{0} k)
    isTerminalTop).comp (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
      (K.simplexIncl σ))
  exact (Sheaf.isConstant_iff_mem_essImage (J := _) (hT := isTerminalTop)
    (adj := adj.ofNatIsoRight (Iso.refl _)) _).mpr (Functor.obj_mem_essImage _ V)

/-- A zero sheaf is S-constructible. -/
theorem sConstructible_of_isZero {F : K.Sheaves k} (hF : IsZero F) : K.sConstructible k F := by
  intro σ _
  have h₁ := Functor.map_isZero (TopCat.Sheaf.pullback (ModuleCat.{0} k) (K.simplexIncl σ)) hF
  exact Sheaf.isConstant_of_iso (J := _)
    (h₁.iso (Functor.map_isZero (constantSheaf _ _) (isZero_zero (ModuleCat.{0} k))))

/-- S-constructibility is invariant under isomorphism. -/
theorem sConstructible_of_iso {F G : K.Sheaves k} (e : F ≅ G) (hF : K.sConstructible k F) :
    K.sConstructible k G := by
  intro σ hσ
  have := hF σ hσ
  exact Sheaf.isConstant_congr (J := _)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (K.simplexIncl σ)).mapIso e)

/-- On the empty complex every sheaf is S-constructible (there is no simplex to test). -/
theorem sConstructible_emptyComplex (F : emptyComplex.Sheaves k) :
    emptyComplex.sConstructible k F :=
  fun σ hσ => absurd hσ (not_mem_emptyComplex σ)

/-- The midpoint `(1/2, 1/2)` lies in the open simplex of the edge. -/
lemma half_mem_openSimplex : (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ openSimplex Finset.univ :=
  ⟨fun p hp => absurd (Finset.mem_univ p) hp, fun _ _ => one_half_pos, by norm_num⟩

/-- The point `(1/3, 2/3)` lies in the open simplex of the edge. -/
lemma third_mem_openSimplex : (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ openSimplex Finset.univ :=
  ⟨fun p hp => absurd (Finset.mem_univ p) hp, fun p _ => by fin_cases p <;> norm_num,
    by simp only [Fin.sum_univ_two]; norm_num⟩

/-- The midpoint of the edge. -/
noncomputable def edgeMidpoint : edge.polyhedron :=
  ⟨_, Finset.univ, Finset.univ_nonempty, half_mem_openSimplex⟩

/-- The point `(1/3, 2/3)` of the edge. -/
noncomputable def edgeThird : edge.polyhedron :=
  ⟨_, Finset.univ, Finset.univ_nonempty, third_mem_openSimplex⟩

/-- The pushforward of a skyscraper presheaf is the skyscraper presheaf at the image point. -/
lemma pushforward_skyscraperPresheaf {X Y : TopCat.{0}} (f : Y ⟶ X) (y : Y)
    [∀ U : Opens Y, Decidable (y ∈ U)] [∀ U : Opens X, Decidable (f y ∈ U)]
    (A : ModuleCat.{0} k) :
    (TopCat.Presheaf.pushforward _ f).obj (skyscraperPresheaf y A) =
      skyscraperPresheaf (f y) A := by
  convert_to @skyscraperPresheaf X (f y)
    (fun U => ‹∀ U : Opens Y, Decidable (y ∈ U)› ((Opens.map f).obj U)) _ _ _ A = _ <;> congr

/-- The skyscraper sheaf `k` at the midpoint of the edge is not S-constructible: its restriction
to the open edge is not constant. Proof: if that restriction `G` were `const V`, then for every
point `y` of the open edge, `Hom(G, k_y) ≃ Hom(V, k)` (constant sheaf ⊣ global sections), and
`Hom(G, k_y) ≃ Hom(k_mid, k_y) ≃ Hom((k_mid)_y, k)` (pullback ⊣ pushforward, stalk ⊣
skyscraper). This is `End(k) ≠ 0` at `y = mid` and `0` at `y = (1/3, 2/3)`. -/
theorem not_sConstructible_skyscraper
    [∀ U : Opens edge.polyhedron, Decidable (edgeMidpoint ∈ U)] :
    ¬ edge.sConstructible k (skyscraperSheaf edgeMidpoint (ModuleCat.of k k)) := by
  classical
  intro h
  have hc := h Finset.univ Finset.univ_nonempty
  set f := edge.simplexIncl Finset.univ
  set S := skyscraperSheaf edgeMidpoint (ModuleCat.of k k)
  set G := (TopCat.Sheaf.pullback (ModuleCat.{0} k) f).obj S
  obtain ⟨V, ⟨e⟩⟩ := hc.mem_essImage
  let E := TopCat.of {x : edge.polyhedron // x.1 ∈ openSimplex Finset.univ}
  let y₀ : E := ⟨edgeMidpoint, half_mem_openSimplex⟩
  let y₁ : E := ⟨edgeThird, third_mem_openSimplex⟩
  have e₁ (y : E) : (G ⟶ skyscraperSheaf y (ModuleCat.of k k)) ≃ (V ⟶ ModuleCat.of k k) :=
    (e.homCongr (Iso.refl _)).symm.trans <|
      ((constantSheafAdj (Opens.grothendieckTopology E) (ModuleCat.{0} k) isTerminalTop).homEquiv
        V _).trans <| Iso.homCongr (Iso.refl V) (eqToIso (if_pos trivial))
  have e₂ (y : E) : (G ⟶ skyscraperSheaf y (ModuleCat.of k k)) ≃
      (S ⟶ skyscraperSheaf (f y) (ModuleCat.of k k)) :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f).homEquiv S _).trans <|
      Iso.homCongr (Iso.refl S) <| (fullyFaithfulSheafToPresheaf _ _).preimageIso
        (eqToIso (pushforward_skyscraperPresheaf k f y _))
  have e₃ (p : edge.polyhedron) : (S ⟶ skyscraperSheaf p (ModuleCat.of k k)) ≃
      (TopCat.Presheaf.stalk S.obj p ⟶ ModuleCat.of k k) :=
    ((stalkSkyscraperSheafAdjunction p).homEquiv S _).symm
  let ε : (ModuleCat.of k k ⟶ ModuleCat.of k k) ≃
      (TopCat.Presheaf.stalk S.obj (f y₁) ⟶ ModuleCat.of k k) :=
    (Iso.homCongr (skyscraperPresheafStalkOfSpecializes edgeMidpoint (ModuleCat.of k k)
      (specializes_refl _ : edgeMidpoint ⤳ f y₀)) (Iso.refl _)).symm.trans <|
      (e₃ _).symm.trans <| (e₂ y₀).symm.trans <| (e₁ y₀).trans <| (e₁ y₁).symm.trans <|
        (e₂ y₁).trans (e₃ _)
  have hne : ¬ edgeMidpoint ⤳ f y₁ := fun hs => by
    have := congrArg (fun x : edge.polyhedron => x.1 0) (specializes_iff_eq.mp hs)
    change (1 / 2 : ℝ) = 1 / 3 at this
    norm_num at this
  have hsub : Subsingleton (TopCat.Presheaf.stalk S.obj (f y₁) ⟶ ModuleCat.of k k) :=
    ⟨fun a b => (IsTerminal.isZero
      (skyscraperPresheafStalkOfNotSpecializesIsTerminal _ _ hne)).eq_of_src a b⟩
  have h10 := ε.injective (Subsingleton.elim (ε (𝟙 _)) (ε 0))
  simpa using congrArg (fun g => g.hom (1 : k)) h10

/-- The open simplex `|σ|` lies in the open star `U(σ)`. -/
theorem mem_openStar_of_mem_openSimplex (σ : Finset ι) (x : K.polyhedron)
    (hx : x.1 ∈ openSimplex σ) : x ∈ K.openStar σ :=
  hx.2.1

/-- A point of `U(σ)` lying in `|τ|` has `σ ⊆ τ`; with the previous proposition,
`U(σ) = ⋃_{τ ⊇ σ} |τ|`. -/
theorem subset_of_mem_openStar (σ τ : Finset ι) (x : K.polyhedron) (hx : x ∈ K.openStar σ)
    (hτ : x.1 ∈ openSimplex τ) : σ ⊆ τ := by
  intro p hp
  by_contra h
  exact (hx p hp).ne' (hτ.1 p h)

/-- The vertex point `δ₀` of the edge. -/
def edgeVertex : edge.polyhedron :=
  ⟨Pi.single 0 1, {0}, edge.singleton_mem 0, fun p hp => Pi.single_eq_of_ne (by simpa using hp) 1,
    fun p hp => by rw [Finset.mem_singleton.mp hp, Pi.single_eq_same]; exact one_pos,
    by rw [Finset.sum_singleton, Pi.single_eq_same]⟩

/-- On the edge, `δ₀ ∈ U({0})` but `δ₀ ∉ U({0, 1})`. -/
theorem edgeVertex_mem_openStar :
    edgeVertex ∈ edge.openStar {0} ∧ edgeVertex ∉ edge.openStar {0, 1} := by
  refine ⟨fun p hp => ?_, fun h => ?_⟩
  · rw [Finset.mem_singleton.mp hp]
    show (0 : ℝ) < (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0
    rw [Pi.single_eq_same]
    exact one_pos
  · have h1 : (0 : ℝ) < (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 :=
      h 1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    exact h1.ne' (Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide) 1)

/-- The sheaf `k_U` of the definition of `IsSAcyclic` (the sheafified free `k`-module on `U`)
corepresents the sections over `U`: `Hom(k_U, F) ≃ F(U)`, naturally in `F`. -/
theorem corepresentableBy_freeSheaf (U : Opens K.polyhedron) :
    Nonempty (((sheafSections (Opens.grothendieckTopology K.polyhedron) (ModuleCat.{0} k)).obj
      (op U) ⋙ forget (ModuleCat.{0} k)).CorepresentableBy
      ((presheafToSheaf _ _).obj (yoneda.obj U ⋙ ModuleCat.free k))) :=
  ⟨(((ModuleCat.adj k).whiskerRight (Opens K.polyhedron)ᵒᵖ).comp
    (sheafificationAdjunction (Opens.grothendieckTopology K.polyhedron) (ModuleCat.{0} k))
      |>.corepresentableBy (yoneda.obj U)).ofIso
    (NatIso.ofComponents (fun F => yonedaEquiv.toIso) fun f => by
      ext x
      exact yonedaEquiv_comp _ _)⟩

/-- `Ext^n(-, F)` is trivial at `X` if it is trivial at an object isomorphic to `X`. -/
lemma subsingleton_ext_of_iso [HasExt.{w} (K.Sheaves k)] {X X' F : K.Sheaves k} (e : X ≅ X')
    (n : ℕ) (h : Subsingleton (Abelian.Ext.{w} X' F n)) :
    Subsingleton (Abelian.Ext.{w} X F n) :=
  ⟨fun a b => by
    rw [← Abelian.Ext.mk₀_id_comp a, ← Abelian.Ext.mk₀_id_comp b, ← e.hom_inv_id,
      ← Abelian.Ext.mk₀_comp_mk₀_assoc, ← Abelian.Ext.mk₀_comp_mk₀_assoc,
      Subsingleton.elim ((Abelian.Ext.mk₀ e.inv).comp a (zero_add n))]⟩

/-- S-acyclicity may be tested against any sheaves `G σ` corepresenting the sections over the
open stars `U(σ)`: the first argument of the `Ext` in `IsSAcyclic` is `k_{U(σ)}` up to
isomorphism, so `IsSAcyclic` says `H^n(U(σ); F) = 0` for `n ≥ 1`. -/
theorem isSAcyclic_iff_of_corepresentableBy [HasExt.{w} (K.Sheaves k)]
    (G : Finset ι → K.Sheaves k)
    (hG : ∀ σ, ((sheafSections (Opens.grothendieckTopology K.polyhedron) (ModuleCat.{0} k)).obj
      (op (K.openStar σ)) ⋙ forget (ModuleCat.{0} k)).CorepresentableBy (G σ))
    (F : K.Sheaves k) :
    K.IsSAcyclic.{w} k F ↔
      ∀ σ ∈ K, ∀ n : ℕ, Subsingleton (Abelian.Ext.{w} (G σ) F (n + 1)) := by
  constructor
  · intro h σ hσ n
    exact subsingleton_ext_of_iso K k
      ((hG σ).uniqueUpToIso (corepresentableBy_freeSheaf K k _).some) _ (h σ hσ n)
  · intro h σ hσ n
    exact subsingleton_ext_of_iso K k
      ((corepresentableBy_freeSheaf K k _).some.uniqueUpToIso (hG σ)) _ (h σ hσ n)

/-- Every injective sheaf is S-acyclic. -/
theorem isSAcyclic_of_injective [HasExt.{w} (K.Sheaves k)] (F : K.Sheaves k) [Injective F] :
    K.IsSAcyclic.{w} k F :=
  fun _ _ _ => ⟨fun a b => (Abelian.Ext.eq_zero_of_injective (C := K.Sheaves k) a).trans
    (Abelian.Ext.eq_zero_of_injective (C := K.Sheaves k) b).symm⟩

/-- On the empty complex every sheaf is S-acyclic (there is no open star to test). -/
theorem isSAcyclic_emptyComplex [HasExt.{w} (emptyComplex.Sheaves k)]
    (F : emptyComplex.Sheaves k) : emptyComplex.IsSAcyclic.{w} k F :=
  fun σ hσ => absurd hσ (not_mem_emptyComplex σ)

/-- The complex with the object `F` in every degree and zero differentials. -/
def everywhere {C : Type*} [Category* C] [Preadditive C] (F : C) : CochainComplex C ℤ where
  X _ := F
  d _ _ := 0

/-- In the derived category, a nonzero object placed in every degree is not bounded below. -/
lemma not_plus_everywhere {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C] (F : C)
    (hF : ¬ IsZero F) :
    ¬ DerivedCategory.TStructure.t.plus (DerivedCategory.Q.obj (everywhere F)) := by
  rintro ⟨n, hn⟩
  have h := (DerivedCategory.isZero_of_isGE (hX := hn) _ n (n - 1) (by lia)).of_iso
    ((DerivedCategory.homologyFunctorFactors _ (n - 1)).app (everywhere F)).symm
  exact hF (h.of_iso (ShortComplex.HomologyData.ofZeros
    ((everywhere F).sc (n - 1)) rfl rfl).left.homologyIso.symm)

section

variable [HasDerivedCategory.{w} (K.Sheaves k)]

/-- Every cohomology sheaf of an S-constructible sheaf placed in degree `m` is S-constructible. -/
lemma sConstructible_homology_single (F : K.Sheaves k) (hF : K.sConstructible k F) (m n : ℤ) :
    K.sConstructible k ((DerivedCategory.homologyFunctor _ n).obj
      ((DerivedCategory.singleFunctor _ m).obj F)) := by
  rcases lt_trichotomy n m with h | rfl | h
  · exact sConstructible_of_isZero K k (DerivedCategory.isZero_of_isGE _ m n h)
  · exact sConstructible_of_iso K k
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app F).symm hF
  · exact sConstructible_of_isZero K k (DerivedCategory.isZero_of_isLE _ m n h)

/-- An S-constructible sheaf placed in any degree, negative ones included, lies in
`D⁺_{S-const}(S)`. -/
theorem plusSConstructible_single (F : K.Sheaves k) (hF : K.sConstructible k F) (m : ℤ) :
    K.plusSConstructible.{w} k ((DerivedCategory.singleFunctor _ m).obj F) :=
  ⟨⟨m, inferInstanceAs (DerivedCategory.IsGE _ m)⟩, sConstructible_homology_single K k F hF m⟩

/-- `D⁺_{S-const}(S)` is a triangulated subcategory of `D(Mod(S))`: it contains `0` and is stable
under cones and under the shifts in both directions. -/
theorem plusSConstructible_isTriangulated : (K.plusSConstructible.{w} k).IsTriangulated :=
  inferInstanceAs (DerivedCategory.TStructure.t.plus ⊓
    DerivedCategory.homologyIn (K.sConstructible k)).IsTriangulated

/-- A complex of S-constructible sheaves that is zero in all degrees below some integer lies in
`D⁺_{S-const}(S)`: its cohomology sheaves are S-constructible. -/
theorem plusSConstructible_Q_obj (F : CochainComplex (K.Sheaves k) ℤ)
    (hF : ∀ i, K.sConstructible k (F.X i)) (n : ℤ) (hn : ∀ i < n, IsZero (F.X i)) :
    K.plusSConstructible.{w} k (DerivedCategory.Q.obj F) := by
  have : F.IsStrictlyGE n := (CochainComplex.isStrictlyGE_iff F n).2 hn
  refine ⟨⟨n, F, Iso.refl _, this⟩, fun i => sConstructible_of_iso K k
    ((DerivedCategory.homologyFunctorFactors _ i).app F).symm ?_⟩
  exact (K.sConstructible k).prop_of_isColimit_cokernelCofork (F.homologyIsCokernel _ i rfl)
    (hF _) ((K.sConstructible k).prop_of_isLimit_kernelFork (F.cyclesIsKernel i _ rfl) (hF _) (hF _))

/-- A nonzero sheaf placed in every degree, with zero differentials, is not in `D⁺_{S-const}(S)`:
its cohomology does not vanish below any degree. -/
theorem not_plusSConstructible_everywhere (F : K.Sheaves k) (hF : ¬ IsZero F) :
    ¬ K.plusSConstructible.{w} k (DerivedCategory.Q.obj (everywhere F)) :=
  fun h => not_plus_everywhere F hF h.1

/-- A sheaf that is not S-constructible, placed in degree `0`, is not in `D⁺_{S-const}(S)`: the
constructibility of the cohomology sheaves is tested. -/
theorem not_plusSConstructible_single_zero (F : K.Sheaves k) (hF : ¬ K.sConstructible k F) :
    ¬ K.plusSConstructible.{w} k ((DerivedCategory.singleFunctor _ 0).obj F) := fun h =>
  hF (sConstructible_of_iso K k
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app F) (h.2 0))

end

/-- The skyscraper sheaf `k` at the midpoint of the edge, placed in degree `0`, is not in
`D⁺_{S-const}(S)`, although its cohomology vanishes in negative degrees. -/
theorem not_plusSConstructible_skyscraper [HasDerivedCategory.{w} (edge.Sheaves k)]
    [∀ U : Opens edge.polyhedron, Decidable (edgeMidpoint ∈ U)] :
    ¬ edge.plusSConstructible.{w} k ((DerivedCategory.singleFunctor _ 0).obj
      (skyscraperSheaf edgeMidpoint (ModuleCat.of k k))) :=
  not_plusSConstructible_single_zero edge k _ (not_sConstructible_skyscraper k)

section

/-- `S-Const(S)` is an abelian category: the closure properties that `D(S-Const(S))` takes as
hypotheses hold for every simplicial complex. -/
theorem sConst_abelian : Nonempty (Abelian (K.SConst k)) := ⟨inferInstance⟩

variable [(K.sConstructible k).ContainsZero] [(K.sConstructible k).IsClosedUnderKernels]
  [(K.sConstructible k).IsClosedUnderCokernels] [(K.sConstructible k).IsClosedUnderFiniteProducts]
  [HasDerivedCategory.{w} (K.SConst k)]

/-- An S-constructible sheaf placed in any degree, negative ones included, lies in
`D⁺(S-Const(S))`. -/
theorem plusSConst_single (F : K.SConst k) (m : ℤ) :
    K.plusSConst.{w} k ((DerivedCategory.singleFunctor (K.SConst k) m).obj F) :=
  ⟨m, inferInstanceAs (DerivedCategory.IsGE _ m)⟩

/-- A nonzero S-constructible sheaf placed in every degree, with zero differentials, is not in
`D⁺(S-Const(S))`. -/
theorem not_plusSConst_everywhere (F : K.SConst k) (hF : ¬ IsZero F) :
    ¬ K.plusSConst.{w} k (DerivedCategory.Q.obj (everywhere F)) :=
  not_plus_everywhere F hF

/-- `D⁺(S-Const(S))` is a triangulated subcategory of `D(S-Const(S))`. -/
theorem plusSConst_isTriangulated : (K.plusSConst.{w} k).IsTriangulated :=
  inferInstance

/-- An object of `D(S-Const(S))` lies in `D⁺(S-Const(S))` exactly if it is isomorphic to a complex
of S-constructible sheaves that is zero in all degrees below some integer. -/
theorem plusSConst_iff_exists_complex (X : K.DerivedSConst.{w} k) :
    K.plusSConst.{w} k X ↔ ∃ (n : ℤ) (F : CochainComplex (K.SConst k) ℤ),
      (∀ i < n, IsZero (F.X i)) ∧ Nonempty (X ≅ DerivedCategory.Q.obj F) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨F, hF, e⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE (hX := hn) X n
    exact ⟨n, F, fun i hi => F.isZero_of_isStrictlyGE n i hi, e⟩
  · rintro ⟨n, F, hF, ⟨e⟩⟩
    have : F.IsStrictlyGE n := (CochainComplex.isStrictlyGE_iff F n).2 hF
    exact ⟨n, F, e, this⟩

end

end AbstractSimplicialComplex.Sanity
