/-
Triangles in a diagram of 2-categories over the finite pointed sets.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Images
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Strings

/-!
# Triangles of strings of 1-morphisms

A diagram of 2-categories over Segal's category `Γ` is given by the categories of its strings of
1-morphisms. Composition of 1-morphisms is then a relation, given by the strings of length two with
sides isomorphic to given edges. Maps of the two short sides of such triangles induce a map of the
long sides, functorially, and the two ways to do this along the faces of a 3-simplex agree. All
strings come with their images under the maps of finite pointed sets.

## Main definitions

* `FurtherProofs.CatC.IsStringGamma Q`: diagrams of 2-categories given by strings.
* `FurtherProofs.CatC.Simplices Q n m`, `face`, `edge`, `vertex`: strings and their faces.
* `FurtherProofs.CatC.Triangle a b c`, `Triangle.map`: triangles with given sides and the map of
  long sides.
* `FurtherProofs.CatC.IsTetra`: the faces of a 3-simplex.
* `FurtherProofs.CatC.Triangle.left`, `right`: degenerate triangles.

## Main results

* `FurtherProofs.CatC.IsTetra.map_map`: composition of maps of edges is associative.
* `FurtherProofs.CatC.IsTetra.last`: four of the five faces of a 4-simplex determine the last one.
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe

noncomputable section

namespace FurtherProofs.CatC

/-- A diagram of 2-categories over Segal's category, given by its strings of 1-morphisms: the
columns are simplicial categories of strings and the objects form a discrete category. -/
class IsStringGamma (Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}) : Prop where
  /-- The columns are simplicial categories of strings. -/
  isStringColumn : ∀ m, IsStringColumn (Prod.sectR m SimplexCategoryᵒᵖ ⋙ Q)
  /-- The objects form a discrete category. -/
  isDiscrete : ∀ m, IsDiscrete (Q.obj (m, op ⦋0⦌))

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} {m k l : SegalGamma}

variable (Q) in
/-- The strings of length `n` over `⟨m⟩`, with all their images. -/
abbrev Simplices (n : ℕ) (m : SegalGamma) : Type :=
  Images ((Functor.curry.obj Q).flip.obj (op ⦋n⦌)) m

/-- The restriction of strings. -/
abbrev face {a b : ℕ} (s : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) : Simplices Q b m ⥤ Simplices Q a m :=
  Images.change ((Functor.curry.obj Q).flip.map s.op)

/-- The edges of a string. -/
abbrev edge {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) : Simplices Q n m ⥤ Simplices Q 1 m :=
  face (SimplexCategory.mkOfLe i j h)

/-- The first side of a triangle. -/
abbrev side₀₁ : Simplices Q 2 m ⥤ Simplices Q 1 m :=
  edge (show (0 : Fin 3) ≤ 1 by decide)

/-- The second side of a triangle. -/
abbrev side₁₂ : Simplices Q 2 m ⥤ Simplices Q 1 m :=
  edge (show (1 : Fin 3) ≤ 2 by decide)

/-- The long side of a triangle. -/
abbrev side₀₂ : Simplices Q 2 m ⥤ Simplices Q 1 m :=
  edge (show (0 : Fin 3) ≤ 2 by decide)

/-- The vertices of a string. -/
abbrev vertex {n : ℕ} (i : Fin (n + 1)) : Simplices Q n m ⥤ Simplices Q 0 m :=
  face (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)

theorem face_comp {a b c : ℕ} {s : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌}
    {t : (⦋b⦌ : SimplexCategory) ⟶ ⦋c⦌} {r : (⦋a⦌ : SimplexCategory) ⟶ ⦋c⦌} (h : s ≫ t = r) :
    face t ⋙ face s = face (Q := Q) (m := m) r := by
  subst h
  exact congrArg Images.change ((Functor.curry.obj Q).flip.map_comp t.op s.op).symm

theorem face_id (a : ℕ) : face (𝟙 ⦋a⦌) = 𝟭 (Simplices Q a m) :=
  congrArg Images.change ((Functor.curry.obj Q).flip.map_id (op ⦋a⦌))

theorem mkOfLe_comp {d n : ℕ} (s : (⦋d⦌ : SimplexCategory) ⟶ ⦋n⦌) {a b : Fin (d + 1)} (h : a ≤ b) :
    SimplexCategory.mkOfLe a b h ≫ s = SimplexCategory.mkOfLe (s.toOrderHom a) (s.toOrderHom b)
      (s.toOrderHom.monotone h) :=
  SimplexCategory.Hom.ext_one_left _ _

theorem mkOfLeComp_comp {d n : ℕ} (s : (⦋d⦌ : SimplexCategory) ⟶ ⦋n⦌) {a b c : Fin (d + 1)}
    (h : a ≤ b) (h' : b ≤ c) : SimplexCategory.mkOfLeComp a b c h h' ≫ s =
      SimplexCategory.mkOfLeComp (s.toOrderHom a) (s.toOrderHom b) (s.toOrderHom c)
        (s.toOrderHom.monotone h) (s.toOrderHom.monotone h') := by
  ext i
  match i with
  | 0 | 1 | 2 => rfl

/-- The map `⦋3⦌ ⟶ ⦋n⦌` with given values. -/
def quad {n : ℕ} {i j l o : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ o) :
    (⦋3⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun | 0 => i | 1 => j | 2 => l | 3 => o,
    Fin.monotone_iff_le_succ.2 fun | 0 => h | 1 => h' | 2 => h''⟩

/-- A triangle with given sides, up to isomorphism. -/
structure Triangle (a b c : Simplices Q 1 m) : Type where
  /-- The triangle. -/
  val : Simplices Q 2 m
  /-- Its first side. -/
  fst : side₀₁.obj val ≅ a
  /-- Its second side. -/
  snd : side₁₂.obj val ≅ b
  /-- Its long side. -/
  long : side₀₂.obj val ≅ c

theorem edge_face {d n : ℕ} (s : (⦋d⦌ : SimplexCategory) ⟶ ⦋n⦌) (T : Simplices Q n m)
    {i j : Fin (d + 1)} (h : i ≤ j) :
    (edge h).obj ((face s).obj T) = (edge (s.toOrderHom.monotone h)).obj T :=
  Functor.congr_obj (face_comp (mkOfLe_comp s h)) T

/-- The triangle of three vertices of a string. -/
def Triangle.ofString {n : ℕ} (T : Simplices Q n m) {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    Triangle ((edge h).obj T) ((edge h').obj T) ((edge (h.trans h')).obj T) where
  val := (face (SimplexCategory.mkOfLeComp i j l h h')).obj T
  fst := eqToIso (edge_face _ T _)
  snd := eqToIso (edge_face _ T _)
  long := eqToIso (edge_face _ T _)

section Strings

variable [hQ : IsStringGamma Q] {n : ℕ}

/-- Morphisms of the front part and of the last edge combine. -/
theorem exists_hom {V W : Simplices Q (n + 1) m}
    (u : (face (Canon.SimplicialSpace.frontIncl n 1)).obj V ⟶
      (face (Canon.SimplicialSpace.frontIncl n 1)).obj W)
    (v : (face (Canon.SimplicialSpace.backIncl n 1)).obj V ⟶
      (face (Canon.SimplicialSpace.backIncl n 1)).obj W) :
    ∃ w : V ⟶ W, (face (Canon.SimplicialSpace.frontIncl n 1)).map w = u ∧
      (face (Canon.SimplicialSpace.backIncl n 1)).map w = v := by
  obtain ⟨w, hw, hw'⟩ := (hQ.isStringColumn m).exists_hom (x := (Images.eval _ m).obj V)
    (y := (Images.eval _ m).obj W) ((Images.eval _ m).map u) ((Images.eval _ m).map v)
  obtain ⟨w, rfl⟩ := (Images.eval _ m).map_surjective w
  exact ⟨w, (Images.eval _ m).map_injective hw, (Images.eval _ m).map_injective hw'⟩

/-- A morphism is known by its front part and its last edge. -/
theorem hom_ext {V W : Simplices Q (n + 1) m} {u v : V ⟶ W}
    (h : (face (Canon.SimplicialSpace.frontIncl n 1)).map u =
      (face (Canon.SimplicialSpace.frontIncl n 1)).map v)
    (h' : (face (Canon.SimplicialSpace.backIncl n 1)).map u =
      (face (Canon.SimplicialSpace.backIncl n 1)).map v) : u = v :=
  (Images.eval _ m).map_injective ((hQ.isStringColumn m).hom_ext _ _
    (congrArg (Images.eval _ m).map h) (congrArg (Images.eval _ m).map h'))

/-- A string and an edge that starts where it ends have a composite. -/
theorem exists_obj (x : Simplices Q n m) (y : Simplices Q 1 m)
    (h : (vertex (Fin.last n)).obj x = (vertex 0).obj y) :
    ∃ z : Simplices Q (n + 1) m,
      Nonempty ((face (Canon.SimplicialSpace.frontIncl n 1)).obj z ≅ x) ∧
        Nonempty ((face (Canon.SimplicialSpace.backIncl n 1)).obj z ≅ y) := by
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := (hQ.isStringColumn m).exists_obj ((Images.eval _ m).obj x)
    ((Images.eval _ m).obj y) (congrArg (Images.eval _ m).obj h)
  obtain ⟨z, rfl⟩ := Images.eval_surjective (F := (Functor.curry.obj Q).flip.obj (op ⦋n + 1⦌)) z
  exact ⟨z, ⟨(Images.eval _ m).preimageIso e⟩, ⟨(Images.eval _ m).preimageIso e'⟩⟩

instance : IsDiscrete (Simplices Q 0 m) where
  subsingleton x y := ⟨fun _ _ => (Images.eval _ m).map_injective
    (((hQ.isDiscrete m).subsingleton ((Images.eval _ m).obj x) ((Images.eval _ m).obj y)).elim _ _)⟩
  eq_of_hom f := Images.eval_injective ((hQ.isDiscrete m).eq_of_hom ((Images.eval _ m).map f))

/-- Morphisms of the two short sides of a triangle combine. -/
theorem exists_hom_two {V W : Simplices Q 2 m}
    (p : side₀₁.obj V ⟶ side₀₁.obj W) (q : side₁₂.obj V ⟶ side₁₂.obj W) :
    ∃ w : V ⟶ W, side₀₁.map w = p ∧ side₁₂.map w = q := by
  have key : ∀ {u v : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌}, u = Canon.SimplicialSpace.frontIncl 1 1 →
      v = Canon.SimplicialSpace.backIncl 1 1 → ∀ (p : (face u).obj V ⟶ (face u).obj W)
        (q : (face v).obj V ⟶ (face v).obj W), ∃ w, (face u).map w = p ∧ (face v).map w = q := by
    rintro _ _ rfl rfl p q
    exact exists_hom p q
  exact key (SimplexCategory.Hom.ext_one_left _ _) (SimplexCategory.Hom.ext_one_left _ _) p q

/-- A morphism of triangles is known by the two short sides. -/
theorem hom_ext_two {V W : Simplices Q 2 m} {u v : V ⟶ W}
    (h : side₀₁.map u = side₀₁.map v) (h' : side₁₂.map u = side₁₂.map v) : u = v := by
  have key : ∀ {s t : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌}, s = Canon.SimplicialSpace.frontIncl 1 1 →
      t = Canon.SimplicialSpace.backIncl 1 1 → (face s).map u = (face s).map v →
        (face t).map u = (face t).map v → u = v := by
    rintro _ _ rfl rfl h h'
    exact hom_ext h h'
  exact key (SimplexCategory.Hom.ext_one_left _ _) (SimplexCategory.Hom.ext_one_left _ _) h h'

/-- Morphisms of the three short edges of a 3-simplex combine. -/
theorem exists_hom_three {V W : Simplices Q 3 m}
    (p : (edge (show (0 : Fin 4) ≤ 1 by decide)).obj V ⟶ (edge _).obj W)
    (q : (edge (show (1 : Fin 4) ≤ 2 by decide)).obj V ⟶ (edge _).obj W)
    (r : (edge (show (2 : Fin 4) ≤ 3 by decide)).obj V ⟶ (edge _).obj W) :
    ∃ w : V ⟶ W, (edge _).map w = p ∧ (edge _).map w = q ∧ (edge _).map w = r := by
  let f : (⦋2⦌ : SimplexCategory) ⟶ ⦋3⦌ :=
    SimplexCategory.mkOfLeComp 0 1 2 (by decide) (by decide)
  have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  obtain ⟨u, hu, hu'⟩ := exists_hom_two (V := (face f).obj V) (W := (face f).obj W)
    (eqToHom (edge_face f V h₀₁) ≫ p ≫ eqToHom (edge_face f W h₀₁).symm)
    (eqToHom (edge_face f V h₁₂) ≫ q ≫ eqToHom (edge_face f W h₁₂).symm)
  have key : ∀ {s : (⦋2⦌ : SimplexCategory) ⟶ ⦋3⦌} {t : (⦋1⦌ : SimplexCategory) ⟶ ⦋3⦌},
      s = Canon.SimplicialSpace.frontIncl 2 1 → t = Canon.SimplicialSpace.backIncl 2 1 →
        ∀ (p : (face s).obj V ⟶ (face s).obj W) (q : (face t).obj V ⟶ (face t).obj W),
          ∃ w, (face s).map w = p ∧ (face t).map w = q := by
    rintro _ _ rfl rfl p q
    exact exists_hom p q
  obtain ⟨w, hw, hw'⟩ := key (s := f) (by ext i; match i with | 0 | 1 | 2 => rfl)
    (SimplexCategory.Hom.ext_one_left _ _) u r
  refine ⟨w, ?_, ?_, hw'⟩
  · exact eq_of_heq ((Functor.hcongr_hom (face_comp (mkOfLe_comp f h₀₁)) w).symm.trans
      ((heq_of_eq ((congrArg side₀₁.map hw).trans hu)).trans
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))))
  · exact eq_of_heq ((Functor.hcongr_hom (face_comp (mkOfLe_comp f h₁₂)) w).symm.trans
      ((heq_of_eq ((congrArg side₁₂.map hw).trans hu')).trans
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))))

namespace Triangle

variable {a b c a' b' c' a'' b'' c'' : Simplices Q 1 m} (V : Triangle a b c)
  (V' : Triangle a' b' c') (V'' : Triangle a'' b'' c'')

theorem exists_lift (p : a ⟶ a') (q : b ⟶ b') : ∃ w : V.val ⟶ V'.val,
    side₀₁.map w ≫ V'.fst.hom = V.fst.hom ≫ p ∧ side₁₂.map w ≫ V'.snd.hom = V.snd.hom ≫ q := by
  obtain ⟨w, hw, hw'⟩ := exists_hom_two (V.fst.hom ≫ p ≫ V'.fst.inv) (V.snd.hom ≫ q ≫ V'.snd.inv)
  exact ⟨w, by simp [hw], by simp [hw']⟩

/-- Maps of the two short sides of triangles induce one of the long sides. -/
def map (p : a ⟶ a') (q : b ⟶ b') : c ⟶ c' :=
  V.long.inv ≫ side₀₂.map (V.exists_lift V' p q).choose ≫ V'.long.hom

variable {V V' V''}

theorem map_eq {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} (w : V.val ⟶ V'.val)
    (hp : side₀₁.map w ≫ V'.fst.hom = V.fst.hom ≫ p)
    (hq : side₁₂.map w ≫ V'.snd.hom = V.snd.hom ≫ q)
    (hr : side₀₂.map w ≫ V'.long.hom = V.long.hom ≫ r) : V.map V' p q = r := by
  have h := (V.exists_lift V' p q).choose_spec
  rw [map, hom_ext_two ((cancel_mono _).1 (h.1.trans hp.symm))
    ((cancel_mono _).1 (h.2.trans hq.symm)), hr, Iso.inv_hom_id_assoc]

theorem map_self : V.map V (𝟙 a) (𝟙 b) = 𝟙 c :=
  map_eq (𝟙 _) (by simp) (by simp) (by simp)

theorem map_comp (p : a ⟶ a') (q : b ⟶ b') (p' : a' ⟶ a'') (q' : b' ⟶ b'') :
    V.map V' p q ≫ V'.map V'' p' q' = V.map V'' (p ≫ p') (q ≫ q') := by
  obtain ⟨w, hp, hq⟩ := V.exists_lift V' p q
  obtain ⟨w', hp', hq'⟩ := V'.exists_lift V'' p' q'
  refine (map_eq (w ≫ w') ?_ ?_ ?_).symm
  · rw [Functor.map_comp, Category.assoc, hp', reassoc_of% hp]
  · rw [Functor.map_comp, Category.assoc, hq', reassoc_of% hq]
  · rw [map_eq w hp hq (r := V.long.inv ≫ side₀₂.map w ≫ V'.long.hom) (by simp),
      map_eq w' hp' hq' (r := V'.long.inv ≫ side₀₂.map w' ≫ V''.long.hom) (by simp)]
    simp

instance isIso_map (p : a ⟶ a') (q : b ⟶ b') [IsIso p] [IsIso q] : IsIso (V.map V' p q) :=
  ⟨V'.map V (inv p) (inv q), by simp [map_comp, map_self], by simp [map_comp, map_self]⟩

omit hQ in
/-- A triangle with isomorphic sides. -/
@[simps]
def change (V : Triangle a b c) (p : a ≅ a') (q : b ≅ b') (r : c ≅ c') : Triangle a' b' c' :=
  ⟨V.val, V.fst ≪≫ p, V.snd ≪≫ q, V.long ≪≫ r⟩

theorem map_change (V : Triangle a b c) (p : a ≅ a') (q : b ≅ b') (r : c ≅ c') :
    V.map (V.change p q r) p.hom q.hom = r.hom :=
  map_eq (𝟙 V.val) ((congrArg (· ≫ _) (side₀₁.map_id V.val)).trans (Category.id_comp _))
    ((congrArg (· ≫ _) (side₁₂.map_id V.val)).trans (Category.id_comp _))
    ((congrArg (· ≫ _) (side₀₂.map_id V.val)).trans (Category.id_comp _))

/-- The image of a triangle along a map of finite pointed sets. -/
@[simps]
def push (g : m ⟶ k) (V : Triangle a b c) :
    Triangle ((Images.push g).obj a) ((Images.push g).obj b) ((Images.push g).obj c) where
  val := (Images.push g).obj V.val
  fst := (Images.push g).mapIso V.fst
  snd := (Images.push g).mapIso V.snd
  long := (Images.push g).mapIso V.long

theorem push_map (g : m ⟶ k) (p : a ⟶ a') (q : b ⟶ b') :
    (V.push g).map (V'.push g) ((Images.push g).map p) ((Images.push g).map q) =
      (Images.push g).map (V.map V' p q) := by
  obtain ⟨w, hp, hq⟩ := V.exists_lift V' p q
  rw [map_eq w hp hq (r := V.long.inv ≫ side₀₂.map w ≫ V'.long.hom) (by simp)]
  refine map_eq ((Images.push g).map w) ?_ ?_ ?_
  · exact ((Images.push g).map_comp _ _).symm.trans
      ((congrArg (Images.push g).map hp).trans ((Images.push g).map_comp _ _))
  · exact ((Images.push g).map_comp _ _).symm.trans
      ((congrArg (Images.push g).map hq).trans ((Images.push g).map_comp _ _))
  · refine ((Images.push g).map_comp (side₀₂.map w) V'.long.hom).symm.trans
      ((congrArg (Images.push g).map ?_).trans ((Images.push g).map_comp V.long.hom _))
    exact (V.long.hom_inv_id_assoc _).symm

omit hQ in
theorem comp_hom_heq {C : Type*} [Category* C] {x y z : C} (f : x ⟶ y) (h : y = z) :
    HEq (f ≫ (eqToIso h).hom) f :=
  comp_eqToHom_heq f h

omit hQ in
theorem hom_comp_heq {C : Type*} [Category* C] {x y z : C} (h : x = y) (f : y ⟶ z) :
    HEq ((eqToIso h).hom ≫ f) f :=
  eqToHom_comp_heq f h

section

variable {d n n' : ℕ} {s : (⦋d⦌ : SimplexCategory) ⟶ ⦋n⦌} {s' : (⦋d⦌ : SimplexCategory) ⟶ ⦋n'⦌}
  {T : Simplices Q n m} {T' : Simplices Q n' m}

omit hQ in
/-- The map of edges given by a morphism of restrictions. -/
def edgeMap (φ : (face s).obj T ⟶ (face s').obj T') {i j : Fin (d + 1)} (h : i ≤ j) :
    (edge (s.toOrderHom.monotone h)).obj T ⟶ (edge (s'.toOrderHom.monotone h)).obj T' :=
  eqToHom (edge_face s T h).symm ≫ (edge h).map φ ≫ eqToHom (edge_face s' T' h)

omit hQ in
theorem edgeMap_heq (φ : (face s).obj T ⟶ (face s').obj T') {i j : Fin (d + 1)} (h : i ≤ j) :
    HEq (edgeMap φ h) ((edge h).map φ) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

theorem map_ofString (φ : (face s).obj T ⟶ (face s').obj T') {i j l : Fin (d + 1)} (h : i ≤ j)
    (h' : j ≤ l) :
    (ofString T (s.toOrderHom.monotone h) (s.toOrderHom.monotone h')).map
      (ofString T' (s'.toOrderHom.monotone h) (s'.toOrderHom.monotone h')) (edgeMap φ h)
        (edgeMap φ h') = edgeMap φ (h.trans h') := by
  let t := SimplexCategory.mkOfLeComp i j l h h'
  have hT := Functor.congr_obj (face_comp (Q := Q) (m := m) (mkOfLeComp_comp s h h')) T
  have hT' := Functor.congr_obj (face_comp (Q := Q) (m := m) (mkOfLeComp_comp s' h h')) T'
  have hw : HEq (eqToHom hT.symm ≫ (face t).map φ ≫ eqToHom hT') ((face t).map φ) :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  have key {i' j' : Fin 3} (h₀ : i' ≤ j') :
      HEq ((edge h₀).map (eqToHom hT.symm ≫ (face t).map φ ≫ eqToHom hT'))
        (edgeMap φ (t.toOrderHom.monotone h₀)) :=
    (map_heq _ hT.symm hT'.symm hw).trans
      ((Functor.hcongr_hom (face_comp (mkOfLe_comp t h₀)) φ).trans (edgeMap_heq φ _).symm)
  exact map_eq (eqToHom hT.symm ≫ (face t).map φ ≫ eqToHom hT')
    (eq_of_heq ((comp_hom_heq _ _).trans ((key _).trans (hom_comp_heq _ _).symm)))
    (eq_of_heq ((comp_hom_heq _ _).trans ((key _).trans (hom_comp_heq _ _).symm)))
    (eq_of_heq ((comp_hom_heq _ _).trans ((key _).trans (hom_comp_heq _ _).symm)))

end

/-- The two ways to compose maps of three consecutive edges of strings agree. -/
theorem map_map_ofString {n n' : ℕ} {T : Simplices Q n m} {T' : Simplices Q n' m}
    {i j l o : Fin (n + 1)} {i' j' l' o' : Fin (n' + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ o)
    (k₁ : i' ≤ j') (k₂ : j' ≤ l') (k₃ : l' ≤ o') (p : (edge h₁).obj T ⟶ (edge k₁).obj T')
    (q : (edge h₂).obj T ⟶ (edge k₂).obj T') (r : (edge h₃).obj T ⟶ (edge k₃).obj T') :
    (ofString T (h₁.trans h₂) h₃).map (ofString T' (k₁.trans k₂) k₃)
        ((ofString T h₁ h₂).map (ofString T' k₁ k₂) p q) r =
      (ofString T h₁ (h₂.trans h₃)).map (ofString T' k₁ (k₂.trans k₃)) p
        ((ofString T h₂ h₃).map (ofString T' k₂ k₃) q r) := by
  let s := quad h₁ h₂ h₃
  let s' := quad k₁ k₂ k₃
  have h₀₁ : (0 : Fin 4) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 4) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 4) ≤ 3 := by decide
  obtain ⟨φ, hp, hq, hr⟩ := exists_hom_three (V := (face s).obj T) (W := (face s').obj T')
    (eqToHom (edge_face s T h₀₁) ≫ p ≫ eqToHom (edge_face s' T' h₀₁).symm)
    (eqToHom (edge_face s T h₁₂) ≫ q ≫ eqToHom (edge_face s' T' h₁₂).symm)
    (eqToHom (edge_face s T h₂₃) ≫ r ≫ eqToHom (edge_face s' T' h₂₃).symm)
  have hp' : edgeMap φ h₀₁ = p := eq_of_heq ((edgeMap_heq φ h₀₁).trans ((heq_of_eq hp).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))))
  have hq' : edgeMap φ h₁₂ = q := eq_of_heq ((edgeMap_heq φ h₁₂).trans ((heq_of_eq hq).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))))
  have hr' : edgeMap φ h₂₃ = r := eq_of_heq ((edgeMap_heq φ h₂₃).trans ((heq_of_eq hr).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))))
  subst hp' hq' hr'
  exact ((congrArg (fun t => (ofString T (h₁.trans h₂) h₃).map (ofString T' (k₁.trans k₂) k₃) t _)
    (map_ofString φ h₀₁ h₁₂)).trans (map_ofString φ (h₀₁.trans h₁₂) h₂₃)).trans
      ((congrArg ((ofString T h₁ (h₂.trans h₃)).map (ofString T' k₁ (k₂.trans k₃)) _)
        (map_ofString φ h₁₂ h₂₃)).trans (map_ofString φ h₀₁ (h₁₂.trans h₂₃))).symm

end Triangle

/-- Four triangles that are, up to isomorphism, the faces of a 3-simplex with short edges `a`, `b`
and `c`. -/
def IsTetra {a b c ab bc abc : Simplices Q 1 m} (V : Triangle a b ab) (W : Triangle ab c abc)
    (V' : Triangle b c bc) (W' : Triangle a bc abc) : Prop :=
  ∃ (n : ℕ) (T : Simplices Q n m) (i j l o : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ o)
    (p : (edge h).obj T ≅ a) (q : (edge h').obj T ≅ b) (r : (edge h'').obj T ≅ c),
    (Triangle.ofString T (h.trans h') h'').map W
        ((Triangle.ofString T h h').map V p.hom q.hom) r.hom =
      (Triangle.ofString T h (h'.trans h'')).map W' p.hom
        ((Triangle.ofString T h' h'').map V' q.hom r.hom)

namespace IsTetra

variable {a b c ab bc abc : Simplices Q 1 m} {V : Triangle a b ab} {W : Triangle ab c abc}
    {V' : Triangle b c bc} {W' : Triangle a bc abc}

theorem ofString_map_map (H : IsTetra V W V' W') {n : ℕ} {T : Simplices Q n m}
    {i j l o : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ o)
    (p : (edge h).obj T ⟶ a) (q : (edge h').obj T ⟶ b) (r : (edge h'').obj T ⟶ c) :
    (Triangle.ofString T (h.trans h') h'').map W ((Triangle.ofString T h h').map V p q) r =
      (Triangle.ofString T h (h'.trans h'')).map W' p
        ((Triangle.ofString T h' h'').map V' q r) := by
  obtain ⟨n', T', i', j', l', o', k, k', k'', p', q', r', e⟩ := H
  have := Triangle.map_map_ofString h h' h'' k k' k'' (p ≫ p'.inv) (q ≫ q'.inv) (r ≫ r'.inv)
  have := congrArg (· ≫ (Triangle.ofString T' (k.trans k') k'').map W
    ((Triangle.ofString T' k k').map V p'.hom q'.hom) r'.hom) this
  simp only [Triangle.map_comp] at this
  rw [e] at this
  simpa [Triangle.map_comp] using this

/-- The two ways to compose maps of three consecutive edges agree. -/
theorem map_map {a₁ b₁ c₁ ab₁ bc₁ abc₁ : Simplices Q 1 m} {V₁ : Triangle a₁ b₁ ab₁}
    {W₁ : Triangle ab₁ c₁ abc₁} {V₁' : Triangle b₁ c₁ bc₁} {W₁' : Triangle a₁ bc₁ abc₁}
    (H : IsTetra V W V' W') (H₁ : IsTetra V₁ W₁ V₁' W₁') (p : a ⟶ a₁) (q : b ⟶ b₁) (r : c ⟶ c₁) :
    W.map W₁ (V.map V₁ p q) r = W'.map W₁' p (V'.map V₁' q r) := by
  obtain ⟨n', T, i, j, l, o, k, k', k'', p', q', r', e⟩ := H
  have := H₁.ofString_map_map k k' k'' (p'.hom ≫ p) (q'.hom ≫ q) (r'.hom ≫ r)
  rw [← cancel_epi ((Triangle.ofString T (k.trans k') k'').map W
    ((Triangle.ofString T k k').map V p'.hom q'.hom) r'.hom)]
  conv_rhs => rw [e]
  simpa only [Triangle.map_comp] using this

end IsTetra

omit hQ in
theorem vertex_face {d n : ℕ} (s : (⦋d⦌ : SimplexCategory) ⟶ ⦋n⦌) (T : Simplices Q n m)
    (i : Fin (d + 1)) : (vertex i).obj ((face s).obj T) = (vertex (s.toOrderHom i)).obj T :=
  Functor.congr_obj (face_comp (SimplexCategory.Hom.ext_zero_left _ _)) T

/-- Isomorphic strings have the same vertices. -/
theorem vertex_eq {x y : Simplices Q n m} (e : x ≅ y) (i : Fin (n + 1)) :
    (vertex i).obj x = (vertex i).obj y :=
  IsDiscrete.eq_of_hom ((vertex i).map e.hom)

/-- Consecutive edges are the short edges of a string. -/
theorem exists_string (e : Fin (n + 1) → Simplices Q 1 m)
    (h : ∀ i : Fin n, (vertex 1).obj (e i.castSucc) = (vertex 0).obj (e i.succ)) :
    ∃ T : Simplices Q (n + 1) m, ∀ i, Nonempty ((edge (Fin.castSucc_le_succ i)).obj T ≅ e i) := by
  induction n with
  | zero =>
    refine ⟨e 0, fun i => ⟨eqToIso ?_⟩⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact (congrArg (fun s => (face s).obj (e 0)) (SimplexCategory.Hom.ext_one_left _ (𝟙 _))).trans
      (Functor.congr_obj (face_id 1) (e 0))
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih (fun i => e i.castSucc) fun i => h i.castSucc
    obtain ⟨z, ⟨p⟩, ⟨q⟩⟩ := exists_obj T (e (Fin.last _)) (by
      refine Eq.trans ?_ (h (Fin.last n))
      refine Eq.trans ?_ (vertex_eq (hT (Fin.last n)).some 1)
      exact (vertex_face (SimplexCategory.mkOfLe _ _ (Fin.castSucc_le_succ (Fin.last n))) T 1).symm)
    refine ⟨z, Fin.lastCases ⟨eqToIso ?_ ≪≫ q⟩ fun i =>
      ⟨eqToIso ?_ ≪≫ (edge (Fin.castSucc_le_succ i)).mapIso p ≪≫ (hT i).some⟩⟩
    · exact congrArg (fun s => (face s).obj z) (SimplexCategory.Hom.ext_one_left _ _)
    · exact (edge_face (Canon.SimplicialSpace.frontIncl (n + 1) 1) z
        (Fin.castSucc_le_succ i)).symm

namespace Triangle

variable {a b c ab bc abc : Simplices Q 1 m}

omit hQ in
/-- The vertices of the sides of a triangle. -/
theorem vertex_val (V : Simplices Q 2 m) {i j : Fin 3} (h : i ≤ j) (k : Fin 2) :
    (vertex k).obj ((edge h).obj V) =
      (vertex ((SimplexCategory.mkOfLe i j h).toOrderHom k)).obj V :=
  vertex_face _ V k

theorem vertex_fst_snd (V : Triangle a b ab) : (vertex 1).obj a = (vertex 0).obj b :=
  (vertex_eq V.fst 1).symm.trans ((vertex_val V.val _ 1).trans
    ((vertex_val V.val _ 0).symm.trans (vertex_eq V.snd 0)))

theorem vertex_long_zero (V : Triangle a b ab) : (vertex 0).obj ab = (vertex 0).obj a :=
  (vertex_eq V.long 0).symm.trans ((vertex_val V.val _ 0).trans
    ((vertex_val V.val (show (0 : Fin 3) ≤ 1 by decide) 0).symm.trans (vertex_eq V.fst 0)))

theorem vertex_long_one (V : Triangle a b ab) : (vertex 1).obj ab = (vertex 1).obj b :=
  (vertex_eq V.long 1).symm.trans ((vertex_val V.val _ 1).trans
    ((vertex_val V.val (show (1 : Fin 3) ≤ 2 by decide) 1).symm.trans (vertex_eq V.snd 1)))

/-- Consecutive edges have a composite. -/
theorem exists_triangle (h : (vertex 1).obj a = (vertex 0).obj b) :
    ∃ c, Nonempty (Triangle a b c) := by
  obtain ⟨T, hT⟩ := exists_string ![a, b] fun | 0 => h
  exact ⟨side₀₂.obj T, ⟨⟨T, (hT 0).some, (hT 1).some, Iso.refl _⟩⟩⟩

/-- Three triangles around a common edge are faces of a 3-simplex. -/
theorem exists_isTetra (V : Triangle a b ab) (W : Triangle ab c abc) (V' : Triangle b c bc) :
    ∃ W' : Triangle a bc abc, IsTetra V W V' W' := by
  obtain ⟨T, hT⟩ := exists_string ![a, b, c] fun | 0 => V.vertex_fst_snd | 1 => V'.vertex_fst_snd
  have h₀₁ : (0 : Fin 4) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 4) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 4) ≤ 3 := by decide
  let p : (edge h₀₁).obj T ≅ a := (hT 0).some
  let q : (edge h₁₂).obj T ≅ b := (hT 1).some
  let r : (edge h₂₃).obj T ≅ c := (hT 2).some
  let s := asIso ((ofString T h₁₂ h₂₃).map V' q.hom r.hom)
  let t := asIso ((ofString T (h₀₁.trans h₁₂) h₂₃).map W
    ((ofString T h₀₁ h₁₂).map V p.hom q.hom) r.hom)
  exact ⟨(ofString T h₀₁ (h₁₂.trans h₂₃)).change p s t, 3, T, 0, 1, 2, 3, h₀₁, h₁₂, h₂₃, p, q, r,
    (map_change (ofString T h₀₁ (h₁₂.trans h₂₃)) p s t).symm⟩

end Triangle

namespace IsTetra

variable {a b c d ab bc cd abc bcd abcd : Simplices Q 1 m}

/-- Four of the five faces of a 4-simplex determine the last one. -/
theorem last {V₀₁₂ : Triangle a b ab} {V₀₂₃ : Triangle ab c abc} {V₀₃₄ : Triangle abc d abcd}
    {V₁₂₃ : Triangle b c bc} {V₁₃₄ : Triangle bc d bcd} {V₂₃₄ : Triangle c d cd}
    {V₁₂₄ : Triangle b cd bcd} {V₀₁₃ : Triangle a bc abc} {V₀₂₄ : Triangle ab cd abcd}
    {V₀₁₄ : Triangle a bcd abcd} (H : IsTetra V₁₂₃ V₁₃₄ V₂₃₄ V₁₂₄)
    (H₁ : IsTetra V₀₁₂ V₀₂₃ V₁₂₃ V₀₁₃) (H₂ : IsTetra V₀₂₃ V₀₃₄ V₂₃₄ V₀₂₄)
    (H₃ : IsTetra V₀₁₂ V₀₂₄ V₁₂₄ V₀₁₄) : IsTetra V₀₁₃ V₀₃₄ V₁₃₄ V₀₁₄ := by
  obtain ⟨T, hT⟩ := exists_string ![a, b, c, d] fun
    | 0 => V₀₁₂.vertex_fst_snd
    | 1 => V₁₂₃.vertex_fst_snd
    | 2 => V₂₃₄.vertex_fst_snd
  have h₀₁ : (0 : Fin 5) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 5) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 5) ≤ 3 := by decide
  have h₃₄ : (3 : Fin 5) ≤ 4 := by decide
  let p : (edge h₀₁).obj T ≅ a := (hT 0).some
  let q : (edge h₁₂).obj T ≅ b := (hT 1).some
  let r : (edge h₂₃).obj T ≅ c := (hT 2).some
  let s : (edge h₃₄).obj T ≅ d := (hT 3).some
  refine ⟨4, T, 0, 1, 3, 4, h₀₁, h₁₂.trans h₂₃, h₃₄, p,
    asIso ((Triangle.ofString T h₁₂ h₂₃).map V₁₂₃ q.hom r.hom), s, ?_⟩
  rw [asIso_hom, H.ofString_map_map h₁₂ h₂₃ h₃₄, ← H₁.ofString_map_map h₀₁ h₁₂ h₂₃,
    H₂.ofString_map_map (h₀₁.trans h₁₂) h₂₃ h₃₄, H₃.ofString_map_map h₀₁ h₁₂ (h₂₃.trans h₃₄)]

omit hQ in
theorem _root_.FurtherProofs.CatC.Triangle.push_ofString (g : m ⟶ k) {n : ℕ}
    (T : Simplices Q n m) {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    (Triangle.ofString T h h').push g = Triangle.ofString ((Images.push g).obj T) h h' :=
  congr (congr (congrArg (Triangle.mk _) (eqToIso_map (Images.push g) _))
    (eqToIso_map (Images.push g) _)) (eqToIso_map (Images.push g) _)

/-- The images of the faces of a 3-simplex are the faces of its image. -/
theorem push {V : Triangle a b ab} {W : Triangle ab c abc} {V' : Triangle b c bc}
    {W' : Triangle a bc abc} (H : IsTetra V W V' W') (g : m ⟶ k) :
    IsTetra (V.push g) (W.push g) (V'.push g) (W'.push g) := by
  obtain ⟨n, T, i, j, l, o, h, h', h'', p, q, r, e⟩ := H
  refine ⟨n, (Images.push g).obj T, i, j, l, o, h, h', h'', (Images.push g).mapIso p,
    (Images.push g).mapIso q, (Images.push g).mapIso r, ?_⟩
  simp only [← Triangle.push_ofString, Functor.mapIso_hom]
  have := congrArg (Images.push g).map e
  rw [← Triangle.push_map, ← Triangle.push_map, ← Triangle.push_map, ← Triangle.push_map] at this
  exact this

end IsTetra

/-! ### Degenerate triangles -/

/-- The identity of an object. -/
abbrev one : Simplices Q 0 m ⥤ Simplices Q 1 m :=
  face (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

namespace Triangle

variable {p : Simplices Q 0 m} {u f c : Simplices Q 1 m}

omit hQ in
theorem face_eq {a b : ℕ} {s t : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌} (h : s = t) (T : Simplices Q b m) :
    (face s).obj T = (face t).obj T :=
  congrArg (fun s => (face s).obj T) h

omit hQ in
theorem edge_degenerate (s : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) (u : Simplices Q 1 m) {i j : Fin 3}
    (h : i ≤ j) (h₀ : s.toOrderHom i = 0) (h₁ : s.toOrderHom j = 1) :
    (edge h).obj ((face s).obj u) = u :=
  (edge_face s u h).trans ((face_eq (SimplexCategory.Hom.ext_one_left _ (𝟙 _) h₀ h₁) u).trans
    (Functor.congr_obj (face_id 1) u))

omit hQ in
theorem edge_degenerate' (s : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) (u : Simplices Q 1 m) {i j : Fin 3}
    (h : i ≤ j) {k : Fin 2} (h₀ : s.toOrderHom i = k) (h₁ : s.toOrderHom j = k)
    (hu : (vertex k).obj u = p) : (edge h).obj ((face s).obj u) = one.obj p := by
  subst hu
  exact (edge_face s u h).trans ((face_eq (SimplexCategory.Hom.ext_one_left _
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ k) h₀ h₁) u).trans
      (Functor.congr_obj (face_comp rfl) u).symm)

omit hQ in
theorem edge_degenerate_map (s : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) {x y : Simplices Q 1 m} (φ : x ⟶ y)
    {i j : Fin 3} (h : i ≤ j) (h₀ : s.toOrderHom i = 0) (h₁ : s.toOrderHom j = 1) :
    HEq ((edge h).map ((face s).map φ)) φ :=
  Functor.hcongr_hom ((face_comp (SimplexCategory.Hom.ext_one_left
    (SimplexCategory.mkOfLe i j h ≫ s) (𝟙 _) h₀ h₁)).trans (face_id 1)) φ

theorem edge_degenerate_map' (s : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) {x y : Simplices Q 1 m} (φ : x ⟶ y)
    {i j : Fin 3} (h : i ≤ j) {k : Fin 2} (h₀ : s.toOrderHom i = k) (h₁ : s.toOrderHom j = k)
    (hu : (vertex k).obj y = p) :
    HEq ((edge h).map ((face s).map φ)) (𝟙 (one.obj p)) := by
  subst hu
  have e : (vertex k).map φ = eqToHom (IsDiscrete.eq_of_hom ((vertex k).map φ)) :=
    Subsingleton.elim _ _
  refine (Functor.hcongr_hom ((face_comp (SimplexCategory.Hom.ext_one_left
    (SimplexCategory.mkOfLe i j h ≫ s) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
      SimplexCategory.const ⦋0⦌ ⦋1⦌ k) h₀ h₁)).trans (face_comp rfl).symm) φ).trans ?_
  refine (heq_of_eq (congrArg one.map e)).trans ?_
  rw [eqToHom_map]
  exact eqToHom_heq_id_cod _ _ _

omit hQ in
/-- The degenerate triangle with the identity of the end last. -/
def right (hu : (vertex 1).obj u = p) : Triangle u (one.obj p) u where
  val := (face (SimplexCategory.mkOfLeComp 0 1 1 (by decide) (by decide))).obj u
  fst := eqToIso (edge_degenerate _ u _ rfl rfl)
  snd := eqToIso (edge_degenerate' _ u _ rfl rfl hu)
  long := eqToIso (edge_degenerate _ u _ rfl rfl)

omit hQ in
/-- The degenerate triangle with the identity of the start first. -/
def left (hu : (vertex 0).obj u = p) : Triangle (one.obj p) u u where
  val := (face (SimplexCategory.mkOfLeComp 0 0 1 (by decide) (by decide))).obj u
  fst := eqToIso (edge_degenerate' _ u _ rfl rfl hu)
  snd := eqToIso (edge_degenerate _ u _ rfl rfl)
  long := eqToIso (edge_degenerate _ u _ rfl rfl)

theorem ofString_map_right {n : ℕ} {T : Simplices Q n m} {i j : Fin (n + 1)} (h : i ≤ j)
    (hu : (vertex 1).obj u = p) (φ : (edge h).obj T ⟶ u)
    (e : (edge (le_refl j)).obj T = one.obj p) :
    (ofString T h (le_refl j)).map (right hu) φ (eqToHom e) = φ := by
  let s : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
    SimplexCategory.mkOfLeComp 0 1 1 (by decide) (by decide)
  have hT : (face (SimplexCategory.mkOfLeComp i j j h le_rfl)).obj T =
      (face s).obj ((edge h).obj T) :=
    (Functor.congr_obj (face_comp (by ext k; match k with | 0 | 1 | 2 => rfl)) T).symm
  have key : HEq (eqToHom hT ≫ (face s).map φ) ((face s).map φ) := eqToHom_comp_heq _ _
  refine map_eq (eqToHom hT ≫ (face s).map φ) ?_ ?_ ?_
  · exact eq_of_heq ((comp_hom_heq _ _).trans ((map_heq _ hT rfl key).trans
      ((edge_degenerate_map s φ _ rfl rfl).trans (hom_comp_heq _ _).symm)))
  · refine eq_of_heq ((comp_hom_heq _ _).trans ((map_heq _ hT rfl key).trans
      ((edge_degenerate_map' s φ (show (1 : Fin 3) ≤ 2 by decide) (k := 1) rfl rfl hu).trans ?_)))
    exact ((hom_comp_heq _ _).trans (eqToHom_heq_id_cod _ _ e)).symm
  · exact eq_of_heq ((comp_hom_heq _ _).trans ((map_heq _ hT rfl key).trans
      ((edge_degenerate_map s φ _ rfl rfl).trans (hom_comp_heq _ _).symm)))

theorem ofString_map_left {n : ℕ} {T : Simplices Q n m} {i j : Fin (n + 1)} (h : i ≤ j)
    (hu : (vertex 0).obj u = p) (φ : (edge h).obj T ⟶ u)
    (e : (edge (le_refl i)).obj T = one.obj p) :
    (ofString T (le_refl i) h).map (left hu) (eqToHom e) φ = φ := by
  let s : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
    SimplexCategory.mkOfLeComp 0 0 1 (by decide) (by decide)
  have hT : (face (SimplexCategory.mkOfLeComp i i j le_rfl h)).obj T =
      (face s).obj ((edge h).obj T) :=
    (Functor.congr_obj (face_comp (by ext k; match k with | 0 | 1 | 2 => rfl)) T).symm
  have key : HEq (eqToHom hT ≫ (face s).map φ) ((face s).map φ) := eqToHom_comp_heq _ _
  refine map_eq (eqToHom hT ≫ (face s).map φ) ?_ ?_ ?_
  · refine eq_of_heq ((comp_hom_heq _ _).trans ((map_heq _ hT rfl key).trans
      ((edge_degenerate_map' s φ (show (0 : Fin 3) ≤ 1 by decide) (k := 0) rfl rfl hu).trans ?_)))
    exact ((hom_comp_heq _ _).trans (eqToHom_heq_id_cod _ _ e)).symm
  · exact eq_of_heq ((comp_hom_heq _ _).trans ((map_heq _ hT rfl key).trans
      ((edge_degenerate_map s φ _ rfl rfl).trans (hom_comp_heq _ _).symm)))
  · exact eq_of_heq ((comp_hom_heq _ _).trans ((map_heq _ hT rfl key).trans
      ((edge_degenerate_map s φ _ rfl rfl).trans (hom_comp_heq _ _).symm)))

omit hQ in
theorem edge_refl {n : ℕ} (T : Simplices Q n m) {i : Fin (n + 1)} (h : (vertex i).obj T = p) :
    (edge (le_refl i)).obj T = one.obj p := by
  subst h
  exact (Functor.congr_obj (face_comp (SimplexCategory.Hom.ext_one_left
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ i) _)) T).symm

/-- Degenerate triangles are natural. -/
theorem right_map_right {q : Simplices Q 0 m} {w : Simplices Q 1 m} (hu : (vertex 1).obj u = p)
    (hw : (vertex 1).obj w = q) (φ : u ⟶ w) (e : one.obj p = one.obj q) :
    (right hu).map (right hw) φ (eqToHom e) = φ := by
  have h₀₁ : (0 : Fin 2) ≤ 1 := by decide
  have e₀ : (edge h₀₁).obj u = u := (face_eq (SimplexCategory.Hom.ext_one_left _ (𝟙 _)) u).trans
    (Functor.congr_obj (face_id 1) u)
  have e₁ : (edge (le_refl (1 : Fin 2))).obj u = one.obj p := edge_refl u hu
  have h := ofString_map_right h₀₁ hw (eqToHom e₀ ≫ φ) (e₁.trans e)
  rw [← eqToHom_trans e₁ e, ← map_comp (V' := right hu), ofString_map_right h₀₁ hu] at h
  exact (cancel_epi _).1 h

theorem left_map_left {q : Simplices Q 0 m} {w : Simplices Q 1 m} (hu : (vertex 0).obj u = p)
    (hw : (vertex 0).obj w = q) (φ : u ⟶ w) (e : one.obj p = one.obj q) :
    (left hu).map (left hw) (eqToHom e) φ = φ := by
  have h₀₁ : (0 : Fin 2) ≤ 1 := by decide
  have e₀ : (edge h₀₁).obj u = u := (face_eq (SimplexCategory.Hom.ext_one_left _ (𝟙 _)) u).trans
    (Functor.congr_obj (face_id 1) u)
  have e₁ : (edge (le_refl (0 : Fin 2))).obj u = one.obj p := edge_refl u hu
  have h := ofString_map_left h₀₁ hw (eqToHom e₀ ≫ φ) (e₁.trans e)
  rw [← eqToHom_trans e₁ e, ← map_comp (V' := left hu), ofString_map_left h₀₁ hu] at h
  exact (cancel_epi _).1 h

omit hQ in
theorem push_right (hu : (vertex 1).obj u = p) (g : m ⟶ k) :
    (right hu).push g = right (u := (Images.push g).obj u) (p := (Images.push g).obj p)
      (congrArg (Images.push g).obj hu) :=
  congr (congr (congrArg (Triangle.mk _) (eqToIso_map (Images.push g) _))
    (eqToIso_map (Images.push g) _)) (eqToIso_map (Images.push g) _)

omit hQ in
theorem push_left (hu : (vertex 0).obj u = p) (g : m ⟶ k) :
    (left hu).push g = left (u := (Images.push g).obj u) (p := (Images.push g).obj p)
      (congrArg (Images.push g).obj hu) :=
  congr (congr (congrArg (Triangle.mk _) (eqToIso_map (Images.push g) _))
    (eqToIso_map (Images.push g) _)) (eqToIso_map (Images.push g) _)

end Triangle

/-- The degenerate 3-simplex on a triangle at its middle vertex. -/
theorem IsTetra.middle {p : Simplices Q 0 m} {u f c : Simplices Q 1 m} (V : Triangle u f c)
    (hu : (vertex 1).obj u = p) (hf : (vertex 0).obj f = p) :
    IsTetra (Triangle.right hu) V (Triangle.left hf) V := by
  have e : (edge (le_refl (1 : Fin 3))).obj V.val = one.obj p :=
    Triangle.edge_refl V.val ((Triangle.vertex_val V.val (show (0 : Fin 3) ≤ 1 by decide)
      1).symm.trans ((vertex_eq V.fst 1).trans hu))
  refine ⟨2, V.val, 0, 1, 1, 2, by decide, le_rfl, by decide, V.fst, eqToIso e, V.snd, ?_⟩
  rw [eqToIso.hom, Triangle.ofString_map_right, Triangle.ofString_map_left]

/-- The degenerate 3-simplex on a triangle at its first vertex. -/
theorem IsTetra.start {p : Simplices Q 0 m} {u f c : Simplices Q 1 m} (V : Triangle u f c)
    (hu : (vertex 0).obj u = p) (hc : (vertex 0).obj c = p) :
    IsTetra (Triangle.left hu) V V (Triangle.left hc) := by
  have e : (edge (le_refl (0 : Fin 3))).obj V.val = one.obj p :=
    Triangle.edge_refl V.val ((Triangle.vertex_val V.val (show (0 : Fin 3) ≤ 1 by decide)
      0).symm.trans ((vertex_eq V.fst 0).trans hu))
  refine ⟨2, V.val, 0, 0, 1, 2, le_rfl, by decide, by decide, eqToIso e, V.fst, V.snd, ?_⟩
  rw [eqToIso.hom, Triangle.ofString_map_left, Triangle.ofString_map_left]

/-- The degenerate 3-simplex on a triangle at its last vertex. -/
theorem IsTetra.end {p : Simplices Q 0 m} {u f c : Simplices Q 1 m} (V : Triangle u f c)
    (hc : (vertex 1).obj c = p) (hf : (vertex 1).obj f = p) :
    IsTetra V (Triangle.right hc) (Triangle.right hf) V := by
  have e : (edge (le_refl (2 : Fin 3))).obj V.val = one.obj p :=
    Triangle.edge_refl V.val ((Triangle.vertex_val V.val (show (1 : Fin 3) ≤ 2 by decide)
      1).symm.trans ((vertex_eq V.snd 1).trans hf))
  refine ⟨2, V.val, 0, 1, 2, 2, by decide, by decide, le_rfl, V.fst, V.snd, eqToIso e, ?_⟩
  rw [eqToIso.hom, Triangle.ofString_map_right, Triangle.ofString_map_right]

end Strings

end FurtherProofs.CatC

end
