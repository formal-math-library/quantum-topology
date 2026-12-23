import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion.SymmMonInfinity
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra.Classifying

universe u

noncomputable section

namespace SymmMonInfinitySanity

open CategoryTheory Limits Simplicial MonoidalClosed CartesianMonoidalCategory

section

open SSet

/-- The quasi-category of a vertex of `Cat∞`, as in `SSet.IsSmallCategoryVertex`. -/
abbrev vertexQCat (σ : quasicategoryOfQuasicategories.{u} _⦋0⦌) : SSet.{u} :=
  ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift (Fin 1))) QCat.KanCore.{u}
    from σ).obj ⟨⟨0⟩⟩).obj

/-- `IsSmallCategoryVertex` asks for a nerve up to isomorphism: a vertex whose quasi-category is
isomorphic to that of a small-category vertex is itself one. -/
theorem isSmallCategoryVertex_of_iso {σ τ : quasicategoryOfQuasicategories.{u} _⦋0⦌}
    (hσ : IsSmallCategoryVertex σ) (e : vertexQCat τ ≅ vertexQCat σ) :
    IsSmallCategoryVertex τ := by
  obtain ⟨C, ⟨f⟩⟩ := hσ
  exact ⟨C, ⟨e ≪≫ f⟩⟩

/-- The nerve of every small category is a vertex of `Cat` (not counted as a test: it unfolds). -/
theorem isSmallCategoryVertex_nerve (C : Cat.{u, u}) :
    IsSmallCategoryVertex (show quasicategoryOfQuasicategories.{u} _⦋0⦌ from
      simplicialNerveVertex (C := QCat.KanCore.{u}) (⟨nerve C, inferInstance⟩ : QCat.{u})) :=
  ⟨C, ⟨Iso.refl _⟩⟩

/-- Every map `⦋0⦌ ⟶ ⦋1⦌` is a coface `δ 0` or `δ 1`. -/
lemma hom_zero_one (f : ⦋0⦌ ⟶ ⦋1⦌) : f = SimplexCategory.δ 0 ∨ f = SimplexCategory.δ 1 := by
  rcases Fin.exists_fin_two.mp ⟨f.toOrderHom 0, rfl⟩ with h | h
  · right
    ext i
    fin_cases i
    simp [h, SimplexCategory.δ]
  · left
    ext i
    fin_cases i
    simp [h, SimplexCategory.δ]

/-- `Cat` is full in `Cat∞`: an edge lies in `SSet.smallCategories` exactly when both of its
endpoints are small ordinary categories. -/
theorem mem_smallCategories_edge_iff (e : quasicategoryOfQuasicategories.{u} _⦋1⦌) :
    e ∈ smallCategories.{u}.obj _ ↔
      IsSmallCategoryVertex (quasicategoryOfQuasicategories.δ 0 e) ∧
        IsSmallCategoryVertex (quasicategoryOfQuasicategories.δ 1 e) := by
  constructor
  · intro h
    exact ⟨h (SimplexCategory.δ 0), h (SimplexCategory.δ 1)⟩
  · rintro ⟨h0, h1⟩ f
    rcases hom_zero_one f with rfl | rfl
    · exact h0
    · exact h1

/-- The Segal condition at `n = 0`: the value at `⟨0⟩` of a commutative monoid object is terminal
in `h Fun(K, X)` for every `K`. -/
lemma isTerminal_zero_of_mem {X : SSet.{u + 1}}
    {F : ((ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj X) _⦋0⦌}
    (hF : F ∈ (commMonoidObjects X).obj _) (K : SSet.{u + 1}) :
    Nonempty (IsTerminal ((hoFunctor.map (curry (snd K X))).toFunctor.obj
      ((segalDiagram (homOfVertex F)).obj (show FinBasedSet.Skel from (0 : ℕ))))) := by
  have h := hF (𝟙 _)
  simp only [op_id, Functor.map_id_apply] at h
  obtain ⟨hl⟩ := h 0 K
  refine ⟨IsTerminal.ofUniqueHom (fun Y => hl.lift ⟨Y, ⟨fun j => j.as.elim0, ?_⟩⟩) ?_⟩
  · rintro ⟨j⟩
    exact j.elim0
  · intro Y m
    exact hl.hom_ext fun j => j.as.elim0

/-- `SymMonCat∞` imposes the Segal condition at `n = 0`: the value at `⟨0⟩` of each of its vertices
is terminal in `h Fun(K, Cat∞)`. -/
theorem symmMonQCatInfinity_isTerminal_zero
    {F : ((ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj
      quasicategoryOfQuasicategories.{u}) _⦋0⦌}
    (hF : F ∈ symmMonQCatInfinity.{u}.obj _) (K : SSet.{u + 1}) :
    Nonempty (IsTerminal ((hoFunctor.map (curry (snd K _))).toFunctor.obj
      ((segalDiagram (homOfVertex F)).obj (show FinBasedSet.Skel from (0 : ℕ))))) :=
  isTerminal_zero_of_mem hF K

/-- `SymMonCat` imposes the Segal condition at `n = 0` in `Cat`: the value at `⟨0⟩` of each of its
vertices is terminal in `h Fun(K, Cat)`. -/
theorem symmMonCatInfinity_isTerminal_zero
    {F : ((ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj
      smallCategories.{u}.toSSet) _⦋0⦌}
    (hF : F ∈ symmMonCatInfinity.{u}.obj _) (K : SSet.{u + 1}) :
    Nonempty (IsTerminal ((hoFunctor.map (curry (snd K _))).toFunctor.obj
      ((segalDiagram (homOfVertex F)).obj (show FinBasedSet.Skel from (0 : ℕ))))) :=
  isTerminal_zero_of_mem hF K

/-- The edge of `N_Δ(E)` of a morphism `f` of `D` carries, on the paths from `0` to `1`, the
constant map at the vertex `G f` of the mapping space: the value of `G` on `f`, not an identity. -/
theorem nerveToSimplicialNerve_edge {E : Type (u + 1)} [Category.{u} E] [SimplicialCategory E]
    {D : Type (u + 1)} [Category.{u + 1} D] (G : D ⥤ E) {c c' : D} (f : c ⟶ c') :
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) E from
      (nerveToSimplicialNerve G).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f)).map
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = toUnit _ ≫ eHomEquiv SSet.{u} (G.map f) := by
  change nerveChainMap G (ComposableArrows.mk₁ f) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = _
  rw [nerveChainMap, dif_pos (by decide)]
  rfl

/-- The vertex of `Fun(N(Fin_*), Cat)` of a Γ-category is the functor `gammaCategoryToCat C`:
`homOfVertex` recovers it. -/
theorem homOfVertex_gammaCategoryVertex (C : FinBasedSet.Skel ⥤ Cat.{u, u}) :
    homOfVertex (gammaCategoryVertex C) = gammaCategoryToCat C := by
  rw [homOfVertex, gammaCategoryVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- The vertex at `⟨n⟩` of the functor of a Γ-category `C` is the nerve of `C⟨n⟩` (not counted as
a test: it unfolds). -/
theorem gammaCategoryToCat_vertex (C : FinBasedSet.Skel ⥤ Cat.{u, u}) (n : FinBasedSet.Skel) :
    vertexQCat ((gammaCategoryToCat C).app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj n))).1 = nerve (C.obj n) :=
  rfl

end

section NonNerve

open MonoidalCategory Opposite

/-- The value of a vertex of the nerve of a codiscrete category. -/
abbrev val {S : Type} (x : (nerve (Codiscrete S)) _⦋0⦌) : S := Codiscrete.equivFun x 0

/-- The map into the nerve of a codiscrete category given by a function on vertices. -/
def toCodiscreteNerve {K : SSet.{0}} {S : Type} (g : K _⦋0⦌ → S) :
    K ⟶ nerve (Codiscrete S) where
  app n := ↾fun x => Codiscrete.equivFun.symm fun j =>
    g (K.map (SimplexCategory.const ⦋0⦌ n.unop j).op x)
  naturality n m θ := by
    ext x : 3
    apply Codiscrete.equivFun.injective
    funext j
    change g (K.map (SimplexCategory.const ⦋0⦌ m.unop j).op (K.map θ x)) =
      g (K.map (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom j)).op x)
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl

/-- Maps into the nerve of a codiscrete category agree once they agree on vertices. -/
theorem hom_ext_codiscreteNerve {S : Type} {K : SSet.{0}} {g h : K ⟶ nerve (Codiscrete S)}
    (hgh : ∀ x : K _⦋0⦌, g.app _ x = h.app _ x) : g = h := by
  ext n s k
  have hg := ConcreteCategory.congr_hom
    (g.naturality (SimplexCategory.const ⦋0⦌ n.unop k).op) s
  have hh := ConcreteCategory.congr_hom
    (h.naturality (SimplexCategory.const ⦋0⦌ n.unop k).op) s
  simp only [ConcreteCategory.comp_apply] at hg hh
  change Codiscrete.equivFun ((nerve (Codiscrete S)).map
      (SimplexCategory.const ⦋0⦌ n.unop k).op (g.app _ s)) 0 =
    Codiscrete.equivFun ((nerve (Codiscrete S)).map
      (SimplexCategory.const ⦋0⦌ n.unop k).op (h.app _ s)) 0
  rw [← hg, ← hh, hgh]

/-- The constant map `⦋0⦌ ⟶ ⦋0⦌` acts as the identity on vertices. -/
lemma map_const_zero_apply (K : SSet.{0}) (k : K _⦋0⦌) (j : Fin 1) :
    K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ j).op k = k := by
  rw [Subsingleton.elim (α := Fin 1) j 0, SimplexCategory.const_eq_id, op_id,
    Functor.map_id_apply]

/-- `toCodiscreteNerve g` at a vertex has the value `g` of it. -/
lemma val_toCodiscreteNerve {K : SSet.{0}} {S : Type} (g : K _⦋0⦌ → S) (k : K _⦋0⦌) :
    val ((toCodiscreteNerve g).app _ k) = g k := by
  change g (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k) = g k
  rw [map_const_zero_apply]

/-- A vertex of the nerve of a codiscrete category is determined by its value. -/
lemma vertex_ext {S : Type} {x y : (nerve (Codiscrete S)) _⦋0⦌} (h : val x = val y) : x = y := by
  apply Codiscrete.equivFun.injective
  funext j
  rw [Subsingleton.elim (α := Fin 1) j 0]
  exact h

/-- Maps into the nerve of a codiscrete category agree once their values agree on vertices. -/
lemma hom_ext' {S : Type} {K : SSet.{0}} {g h : K ⟶ nerve (Codiscrete S)}
    (hgh : ∀ x : K _⦋0⦌, val (g.app _ x) = val (h.app _ x)) : g = h :=
  hom_ext_codiscreteNerve fun x => vertex_ext (hgh x)

/-- The one object of a simplicial category with endomorphisms `Bool` under `xor`. -/
structure XorPt : Type where
  /-- The trivial datum. -/
  unit : Unit

/-- The mapping simplicial set: the nerve of the codiscrete category on `Bool` (the walking
isomorphism), a Kan complex with two vertices. -/
abbrev boolIso : SSet.{0} := nerve (Codiscrete Bool)

/-- The one-object category with endomorphisms `Bool` under `xor`. -/
instance : Category XorPt where
  Hom _ _ := Bool
  id _ := false
  comp f g := xor f g
  id_comp _ := Bool.false_xor _
  comp_id _ := Bool.xor_false _
  assoc _ _ _ := Bool.xor_assoc _ _ _

/-- The simplicial enrichment: mapping space `boolIso`, composition `xor` on vertices. -/
instance : EnrichedCategory SSet.{0} XorPt where
  Hom _ _ := boolIso
  id _ := toCodiscreteNerve fun _ => false
  comp _ _ _ := toCodiscreteNerve fun p => xor (val p.1) (val p.2)
  id_comp _ _ := hom_ext' fun x => by
    simp only [NatTrans.comp_app_apply]
    rw [val_toCodiscreteNerve]
    exact Bool.false_xor _
  comp_id _ _ := hom_ext' fun x => by
    simp only [NatTrans.comp_app_apply]
    rw [val_toCodiscreteNerve]
    exact Bool.xor_false _
  assoc _ _ _ _ := hom_ext' fun x => by
    simp only [NatTrans.comp_app_apply]
    rw [val_toCodiscreteNerve, val_toCodiscreteNerve]
    exact Bool.xor_assoc _ _ _

/-- The vertex of the monoidal unit of simplicial sets. -/
def unitPt : (𝟙_ SSet.{0}) _⦋0⦌ := PUnit.unit

/-- The monoidal unit of simplicial sets has one vertex. -/
lemma unit_vertex_eq (x : (𝟙_ SSet.{0}) _⦋0⦌) : x = unitPt := rfl

/-- `XorPt` as a simplicial category: its morphisms are the vertices of `boolIso`. -/
instance : SimplicialCategory XorPt where
  homEquiv :=
    { toFun f := toCodiscreteNerve fun _ => f
      invFun g := val (g.app _ unitPt)
      left_inv f := val_toCodiscreteNerve _ _
      right_inv g := hom_ext' fun x => by
        rw [val_toCodiscreteNerve, unit_vertex_eq x] }
  homEquiv_id _ := rfl
  homEquiv_comp f g := hom_ext' fun x => by
    simp only [NatTrans.comp_app_apply]
    change val ((toCodiscreteNerve fun _ => _).app _ x) =
      val ((toCodiscreteNerve (K := boolIso ⊗ boolIso) fun p => xor (val p.1) (val p.2)).app _ _)
    rw [val_toCodiscreteNerve, val_toCodiscreteNerve]
    rfl

/-- The vertex `k` of `Δ[n]`. -/
def stdVertex {n : ℕ} (k : Fin (n + 1)) : (Δ[n] : SSet.{0}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)

/-- The nerve of the codiscrete groupoid on an inhabited type is a Kan complex: a horn extends
to the simplex with the same vertices. -/
theorem kanComplex_codiscreteNerve (S : Type) [Inhabited S] :
    SSet.KanComplex (nerve (Codiscrete S)) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let t := hf.desc
  let v : Fin (n + 2) → S := fun k ↦ by
    classical
    exact if hk : stdVertex k ∈ (Λ[n + 1, i] : SSet.Subcomplex _).obj (op ⦋0⦌) then
      Codiscrete.equivFun (t.app _ ⟨_, hk⟩) 0 else default
  let φ : (Δ[n + 1] : SSet.{0}) ⟶ nerve (Codiscrete S) :=
    SSet.yonedaEquiv.symm (Codiscrete.equivFun.symm v)
  have hφ : Λ[n + 1, i].ι ≫ φ = t := by
    apply hom_ext_codiscreteNerve
    intro x
    have hx : stdVertex ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0) = x.1 := by
      apply SSet.stdSimplex.objEquiv.injective
      ext j : 3
      rw [Subsingleton.elim (α := Fin 1) j 0]
      rfl
    apply Codiscrete.equivFun.injective
    funext j
    rw [Subsingleton.elim (α := Fin 1) j 0]
    change v ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0) = _
    simp only [v]
    rw [dif_pos (hx ▸ x.2)]
    have hx' : (⟨_, hx ▸ x.2⟩ : (Λ[n + 1, i] : SSet.{0}) _⦋0⦌) = x := Subtype.ext hx
    rw [hx']
  refine ⟨φ, fun j hj ↦ ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, hφ]
  exact hf.ι_desc j hj

/-- The coherent nerve of `XorPt`. -/
abbrev xorNerve : SSet.{0} := SimplicialNerve XorPt

/-- `xorNerve` is a quasi-category (Cordier–Porter: its mapping spaces are Kan complexes). -/
theorem quasicategory_xorNerve : xorNerve.Quasicategory :=
  SSet.simplicialNerve_isQuasicategory XorPt fun _ _ => kanComplex_codiscreteNerve Bool

/-- The simplicial thickening of `⦋2⦌`. -/
abbrev thick2 : Type := SimplicialThickening (ULift.{0} (Fin 3))

open Classical in
/-- The value of the triangle `tri c` on a path: `c` on the direct path `0 → 2`, else `false`. -/
def pathVal (c : Bool) (a b : thick2) (p : a ⟶ b) : Bool :=
  if a.as.down = 0 ∧ b.as.down = 2 ∧ ULift.up 1 ∉ p.I then c else false

/-- Off the pair `(0, 2)`, `pathVal` is `false`. -/
lemma pathVal_of_not (c : Bool) {a b : thick2} (p : a ⟶ b)
    (h : ¬ (a.as.down = 0 ∧ b.as.down = 2)) : pathVal c a b p = false := by
  unfold pathVal
  rw [if_neg]
  exact fun h' => h ⟨h'.1, h'.2.1⟩

/-- On a path from `0` to `2` avoiding `1`, `pathVal c` is `c`. -/
lemma pathVal_pos (c : Bool) {a b : thick2} (p : a ⟶ b)
    (h : a.as.down = 0 ∧ b.as.down = 2 ∧ ULift.up 1 ∉ p.I) : pathVal c a b p = c := by
  unfold pathVal
  rw [if_pos h]

/-- On a path through `1`, `pathVal` is `false`. -/
lemma pathVal_mem (c : Bool) {a b : thick2} (p : a ⟶ b) (h : ULift.up 1 ∈ p.I) :
    pathVal c a b p = false := by
  unfold pathVal
  rw [if_neg]
  exact fun h' => h'.2.2 h

/-- The points of a path from `a` to `b` lie between `a` and `b`. -/
lemma le_of_mem {a b : thick2} (p : a ⟶ b) {k : ULift.{0} (Fin 3)} (hk : k ∈ p.I) :
    a.as.down ≤ k.down ∧ k.down ≤ b.as.down :=
  ⟨p.left_le k hk, p.le_right k hk⟩

/-- `pathVal c` turns the union of paths into `xor`. -/
lemma pathVal_comp (c : Bool) {a b d : thick2} (p : a ⟶ b) (q : b ⟶ d) :
    pathVal c a d (p ≫ q) = xor (pathVal c a b p) (pathVal c b d q) := by
  have hab := (le_of_mem p p.right).1
  have hbd := (le_of_mem q q.right).1
  by_cases h : a.as.down = 0 ∧ d.as.down = 2
  · obtain ⟨ha, hd⟩ := h
    have hb : b.as.down = 0 ∨ b.as.down = 1 ∨ b.as.down = 2 := by omega
    rcases hb with hb | hb | hb
    · have hp : ULift.up 1 ∉ p.I := fun h1 => by
        have := (le_of_mem p h1).2
        rw [hb] at this
        exact absurd this (by decide)
      rw [pathVal_of_not c p (fun h' => by rw [hb] at h'; exact absurd h'.2 (by decide)),
        Bool.false_xor]
      by_cases h1 : ULift.up 1 ∈ q.I
      · rw [pathVal_mem c (p ≫ q) (Or.inr h1), pathVal_mem c q h1]
      · rw [pathVal_pos c (p ≫ q) ⟨ha, hd, fun (h : _ ∨ _) => h.elim hp h1⟩,
          pathVal_pos c q ⟨hb, hd, h1⟩]
    · have h1 : ULift.up 1 ∈ (p ≫ q).I := by
        have hb' : b.as = ULift.up 1 := ULift.ext _ _ hb
        exact Or.inl (Set.mem_of_eq_of_mem hb'.symm p.right)
      rw [pathVal_mem c _ h1, pathVal_of_not c p (fun h' => by omega),
        pathVal_of_not c q (fun h' => by omega)]
      rfl
    · have hq : ULift.up 1 ∉ q.I := fun h1 => by
        have := (le_of_mem q h1).1
        rw [hb] at this
        exact absurd this (by decide)
      rw [pathVal_of_not c q (fun h' => by rw [hb] at h'; exact absurd h'.1 (by decide)),
        Bool.xor_false]
      by_cases h1 : ULift.up 1 ∈ p.I
      · rw [pathVal_mem c (p ≫ q) (Or.inl h1), pathVal_mem c p h1]
      · rw [pathVal_pos c (p ≫ q) ⟨ha, hd, fun (h : _ ∨ _) => h.elim h1 hq⟩,
          pathVal_pos c p ⟨ha, hb, h1⟩]
  · rw [pathVal_of_not c _ h, pathVal_of_not c p (fun h' => h ⟨h'.1, by omega⟩),
      pathVal_of_not c q (fun h' => h ⟨by omega, h'.2⟩)]
    rfl

/-- The simplicial functor `thick2 ⥤ XorPt` of a triangle of `xorNerve` whose edges are trivial and
whose 2-cell (the edge of `boolIso` from the composite to the direct path) has value `c`. -/
def tri (c : Bool) : EnrichedFunctor SSet.{0} thick2 XorPt where
  obj _ := ⟨()⟩
  map a b := toCodiscreteNerve fun (x : (nerve (a ⟶ b)) _⦋0⦌) => pathVal c a b (x.obj 0)
  map_id a := hom_ext' fun z => by
    simp only [NatTrans.comp_app_apply]
    rw [val_toCodiscreteNerve]
    exact (pathVal_of_not _ _ fun h => absurd (h.1.symm.trans h.2) (by decide)).trans rfl
  map_comp a b d := hom_ext' fun x => by
    simp only [NatTrans.comp_app_apply]
    rw [val_toCodiscreteNerve]
    exact (pathVal_comp c _ _).trans rfl

/-- The values of `tri c` on the mapping spaces are given by `pathVal c`. -/
lemma val_tri (c : Bool) (a b : thick2) (v : (nerve (a ⟶ b)) _⦋0⦌) :
    val (((tri c).map a b).app _ v) = pathVal c a b (v.obj 0) :=
  val_toCodiscreteNerve (K := nerve (a ⟶ b)) (fun x => pathVal c a b (x.obj 0)) v

/-- The direct path `{0, 2}` from `0` to `2`. -/
def directPath : (⟨ULift.up 0⟩ : thick2) ⟶ ⟨ULift.up 2⟩ where
  I := {ULift.up 0, ULift.up 2}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le k hk := by
    rcases hk with rfl | rfl
    · exact le_rfl
    · exact (show (0 : Fin 3) ≤ 2 by decide)
  le_right k hk := by
    rcases hk with rfl | rfl
    · exact (show (0 : Fin 3) ≤ 2 by decide)
    · exact le_rfl

/-- The two triangles differ: on the direct path their values are `true` and `false`. -/
lemma tri_ne : tri true ≠ tri false := by
  intro h
  have hnot : ULift.up 1 ∉ directPath.I := by
    rintro (h1 | h1) <;> exact absurd (congrArg ULift.down h1) (by decide)
  have := congrArg (fun σ : EnrichedFunctor SSet.{0} thick2 XorPt =>
    val ((σ.map ⟨ULift.up 0⟩ ⟨ULift.up 2⟩).app _ (ComposableArrows.mk₀ directPath))) h
  change pathVal true _ _ directPath = pathVal false _ _ directPath at this
  rw [pathVal_pos true directPath ⟨rfl, rfl, hnot⟩,
    pathVal_pos false directPath ⟨rfl, rfl, hnot⟩] at this
  exact Bool.noConfusion this

/-- `tri c` as a 2-simplex of `xorNerve`. -/
def triS (c : Bool) : xorNerve _⦋2⦌ := tri c

/-- The two 2-simplices `triS true` and `triS false` differ. -/
lemma triS_ne : triS true ≠ triS false := tri_ne

/-- The two 2-simplices have the same face `d₀`. -/
lemma face_zero_eq : xorNerve.δ 0 (triS true) = xorNerve.δ 0 (triS false) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  simp only [eqToHom_refl, Category.comp_id]
  refine hom_ext' fun x => ?_
  change val (((tri true).map _ _).app _ (((SimplicialThickening.functor _).map a b).app _ x)) =
    val (((tri false).map _ _).app _ (((SimplicialThickening.functor _).map a b).app _ x))
  rw [val_tri, val_tri, pathVal_of_not _ _ ?_, pathVal_of_not _ _ ?_]
  all_goals
    obtain ⟨⟨k⟩⟩ := a
    rintro ⟨h, -⟩
    fin_cases k <;> exact absurd h (by decide)

/-- The two 2-simplices have the same face `d₂`. -/
lemma face_two_eq : xorNerve.δ 2 (triS true) = xorNerve.δ 2 (triS false) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  simp only [eqToHom_refl, Category.comp_id]
  refine hom_ext' fun x => ?_
  change val (((tri true).map _ _).app _ (((SimplicialThickening.functor _).map a b).app _ x)) =
    val (((tri false).map _ _).app _ (((SimplicialThickening.functor _).map a b).app _ x))
  rw [val_tri, val_tri, pathVal_of_not _ _ ?_, pathVal_of_not _ _ ?_]
  all_goals
    obtain ⟨⟨k⟩⟩ := b
    rintro ⟨-, h⟩
    fin_cases k <;> exact absurd h (by decide)

/-- The first spine edge of `⦋2⦌` is the face `δ 2`. -/
lemma mkOfSucc_zero (h : 0 < 2) :
    SimplexCategory.mkOfSucc (⟨0, h⟩ : Fin 2) = SimplexCategory.δ 2 := by
  ext i : 3
  fin_cases i <;> rfl

/-- The second spine edge of `⦋2⦌` is the face `δ 0`. -/
lemma mkOfSucc_one (h : 1 < 2) :
    SimplexCategory.mkOfSucc (⟨1, h⟩ : Fin 2) = SimplexCategory.δ 0 := by
  ext i : 3
  fin_cases i <;> rfl

/-- `xorNerve` is isomorphic to the nerve of no category: in a nerve a 2-simplex is determined by
its faces `d₀` and `d₂`. -/
theorem isEmpty_iso_nerve (C : Type) [Category.{0} C] : IsEmpty (xorNerve ≅ nerve C) := by
  constructor
  intro e
  apply triS_ne
  have nat (i : Fin 3) (σ : xorNerve _⦋2⦌) :
      (nerve C).δ i (e.hom.app _ σ) = e.hom.app _ (xorNerve.δ i σ) :=
    (NatTrans.naturality_apply e.hom (SimplexCategory.δ i).op σ).symm
  have hy : e.hom.app _ (triS true) = e.hom.app _ (triS false) := by
    rw [← (Nerve.strictSegal C).spineToSimplex_spine_apply (e.hom.app _ (triS true)),
      ← (Nerve.strictSegal C).spineToSimplex_spine_apply (e.hom.app _ (triS false))]
    congr 1
    apply SSet.Path.ext'
    intro i
    fin_cases i
    · simp only [SSet.spine_arrow]
      rw [mkOfSucc_zero]
      change (nerve C).δ 2 _ = (nerve C).δ 2 _
      rw [nat, nat, face_two_eq]
    · simp only [SSet.spine_arrow]
      rw [mkOfSucc_one]
      change (nerve C).δ 0 _ = (nerve C).δ 0 _
      rw [nat, nat, face_zero_eq]
  have h' := congrArg (e.inv.app (op ⦋2⦌)) hy
  simp only [← ConcreteCategory.comp_apply, Iso.hom_inv_id_app] at h'
  exact h'

/-- `xorNerve` as a vertex of `Cat∞`. -/
def vertexXorNerve : SSet.quasicategoryOfQuasicategories.{0} _⦋0⦌ :=
  SSet.simplicialNerveVertex (C := SSet.QCat.KanCore.{0})
    (⟨xorNerve, quasicategory_xorNerve⟩ : SSet.QCat.{0})

/-- Non-example: the vertex `xorNerve` of `Cat∞` is not a small ordinary category. -/
theorem not_isSmallCategoryVertex_xorNerve : ¬ SSet.IsSmallCategoryVertex vertexXorNerve := by
  rintro ⟨C, ⟨e⟩⟩
  exact (isEmpty_iso_nerve C).false e

/-- Non-example: `SSet.smallCategories` is a proper part of `Cat∞`; the vertex `xorNerve` lies
outside it. -/
theorem vertexXorNerve_not_mem_smallCategories :
    vertexXorNerve ∉ SSet.smallCategories.{0}.obj _ := fun h =>
  not_isSmallCategoryVertex_xorNerve (by simpa using h (𝟙 _))

end NonNerve

end SymmMonInfinitySanity
