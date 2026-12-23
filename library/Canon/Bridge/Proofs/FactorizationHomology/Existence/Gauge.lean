/-
Coherent data on families and their copies with given values are naturally equivalent.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.GaugeReadings
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate
import Canon.Lemmas.PrOperad.Simplices

/-!
# The natural equivalence of a gauge

For a gauge of coherent data on families the readings of the morphisms with a given mark at their
target, the value where the mark is absent and the morphism of the gauge where it is present, give
a diagram for every simplex of families with marked vertices.  Marking by the position on the
interval these diagrams are a map on the cylinder, constant on the vertices, from the map of the
data to that of the replaced data.

* `FamPseudo.Gauge.mixData`: the diagram of a simplex with marked vertices.
* `FamPseudo.Gauge.areNaturallyEquivalentOver_toMap`: the natural equivalence.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}

namespace FamPseudo

namespace Reading

variable {V : FamPseudo k U hC P}

/-- The constant class between equal readings gives the transport. -/
theorem cell_refl_cast {F G : V.Frame} {r r' : F ⟶ G} (h : r = r') (he : r.hom = r'.hom)
    (h' : r.read = r'.read) :
    cell r r' ((Path.Homotopic.Quotient.refl r'.hom).cast he rfl) = eqToHom h' := by
  subst h
  simpa using cell_refl r

/-- A cell followed by a transport of its target. -/
theorem cell_comp_eqToHom {F G : V.Frame} (r : F ⟶ G) {s s' : F ⟶ G} (h : s = s')
    (c : Path.Homotopic.Quotient r.hom s.hom) (h' : s.read = s'.read) :
    cell r s c ≫ eqToHom h' = cell r s' (c.cast rfl (congrArg Reading.hom h).symm) := by
  subst h
  simp

end Reading

namespace Gauge

variable {V : FamPseudo k U hC P} (G : V.Gauge)

/-- The morphism read at a morphism of families whose target has a mark. -/
def mixRead (b : Bool) {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) : V.obj X ⟶ V.obj Y :=
  match b with
  | true => G.read f
  | false => (V.val X Y).obj ⟨f⟩

/-- The reading at a morphism of families whose target has a mark. -/
def mix (b : Bool) {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) : V.frameOf X ⟶ V.frameOf Y :=
  ⟨f, G.mixRead b f,
    match b with
    | true => G.iso f
    | false => 𝟙 _⟩

theorem mix_id (b : Bool) (X : FamIn U hC P) : G.mix b (𝟙 X.1) = 𝟙 (V.frameOf X) := by
  cases b
  · refine Reading.ext' rfl (V.val_id X) ?_
    change 𝟙 _ ≫ eqToHom _ = eqToHom _ ≫ eqToHom (Frame.val_id (V.frameOf X))
    exact (Category.id_comp _).trans (eqToHom_trans _ _).symm
  · exact G.reading_id X

theorem index_mixRead (b : Bool) {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) :
    PrOp.Fam.Hom.index (G.mixRead b f) = OperadicNerve.Fam.Hom.index f := by
  cases b
  · exact V.index_val f
  · exact (strictify G).index_val f

/-- The isomorphism of a triangle with marked vertices. -/
def mixCell (b b' : Bool) {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1}
    {e : X.1 ⟶ Z.1} (c : Path.Homotopic.Quotient e (f ≫ g)) :
    G.mixRead b' e ⟶ G.mixRead b f ≫ G.mixRead b' g :=
  Reading.cell (G.mix b' e) (G.mix b f ≫ G.mix b' g) c

theorem mixCell_congr {b b₂ b' b₂' : Bool} (hb : b = b₂) (hb' : b' = b₂') {X Y Z : FamIn U hC P}
    {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1} {e e' : X.1 ⟶ Z.1} (hf : f = f') (hg : g = g')
    (he : e = e') {c : Path.Homotopic.Quotient e (f ≫ g)}
    {c' : Path.Homotopic.Quotient e' (f' ≫ g')}
    (hc : c = c'.cast he (congrArg₂ (· ≫ ·) hf hg)) :
    (⟨_, _, _, G.mixRead b f, G.mixRead b' g, G.mixRead b' e, G.mixCell b b' c⟩ : Tri k) =
      ⟨_, _, _, G.mixRead b₂ f', G.mixRead b₂' g', G.mixRead b₂' e', G.mixCell b₂ b₂' c'⟩ := by
  subst hb hb' hf hg he
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hc
  subst hc
  rfl

theorem mixCell_false {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1}
    (c : Path.Homotopic.Quotient e (f ≫ g)) : G.mixCell false false c = V.triangleCell c := by
  change Groupoid.inv (𝟙 ((V.val X Z).obj ⟨e⟩)) ≫ (V.val X Z).map c ≫ V.comp f g ≫
    hcomp (𝟙 _) (𝟙 _) = _
  rw [hcomp_id, Category.comp_id]
  exact (congrArg (· ≫ _) ((Category.id_comp _).symm.trans (Groupoid.comp_inv _))).trans
    (Category.id_comp _)

theorem mixCell_true {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1}
    (c : Path.Homotopic.Quotient e (f ≫ g)) :
    G.mixCell true true c = (strictify G).triangleCell c := by
  refine Eq.trans ?_ (Reading.cell_trans (G.reading e) (G.reading (f ≫ g))
    (G.reading f ≫ G.reading g) c (.refl _))
  exact congrArg (Reading.cell (G.reading e) (G.reading f ≫ G.reading g))
    (Path.Homotopic.Quotient.trans_refl c).symm

theorem mixTri_false {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1}
    (c : Path.Homotopic.Quotient e (f ≫ g)) :
    (⟨_, _, _, G.mixRead false f, G.mixRead false g, G.mixRead false e,
        G.mixCell false false c⟩ : Tri k) =
      ⟨_, _, _, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨e⟩,
        V.triangleCell c⟩ := by
  rw [G.mixCell_false c]
  rfl

theorem mixTri_true {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1}
    (c : Path.Homotopic.Quotient e (f ≫ g)) :
    (⟨_, _, _, G.mixRead true f, G.mixRead true g, G.mixRead true e,
        G.mixCell true true c⟩ : Tri k) =
      ⟨_, _, _, ((strictify G).val X Y).obj ⟨f⟩, ((strictify G).val Y Z).obj ⟨g⟩,
        ((strictify G).val X Z).obj ⟨e⟩, (strictify G).triangleCell c⟩ := by
  rw [G.mixCell_true c]
  rfl

theorem mixCell_unit_left (b b' : Bool) {X Z : FamIn U hC P} {f : X.1 ⟶ X.1} (hf : f = 𝟙 X.1)
    {g e : X.1 ⟶ Z.1} {c : Path.Homotopic.Quotient e (f ≫ g)} (he : e = f ≫ g)
    (hc : c = (Path.Homotopic.Quotient.refl (f ≫ g)).cast he rfl)
    (h' : G.mixRead b' e = G.mixRead b f ≫ G.mixRead b' g) :
    G.mixCell b b' c = eqToHom h' := by
  subst hf hc
  refine Reading.cell_refl_cast (r := G.mix b' e) (r' := G.mix b (𝟙 X.1) ≫ G.mix b' g) ?_ he h'
  rw [G.mix_id b X, Category.id_comp]
  subst he
  exact congrArg (fun t => G.mix b' t) (Category.id_comp g)

theorem mixCell_unit_right (b : Bool) {X Y : FamIn U hC P} {f e : X.1 ⟶ Y.1} {g : Y.1 ⟶ Y.1}
    (hg : g = 𝟙 Y.1) {c : Path.Homotopic.Quotient e (f ≫ g)} (he : e = f ≫ g)
    (hc : c = (Path.Homotopic.Quotient.refl (f ≫ g)).cast he rfl)
    (h' : G.mixRead b e = G.mixRead b f ≫ G.mixRead b g) :
    G.mixCell b b c = eqToHom h' := by
  subst hg hc
  refine Reading.cell_refl_cast (r := G.mix b e) (r' := G.mix b f ≫ G.mix b (𝟙 Y.1)) ?_ he h'
  rw [G.mix_id b Y, Category.comp_id]
  subst he
  exact congrArg (fun t => G.mix b t) (Category.comp_id f)

/-- The equation of four marked vertices. -/
theorem mixCell_cocycle (b b' b'' : Bool) {X Y Z T : FamIn U hC P} {f : X.1 ⟶ Y.1}
    {g : Y.1 ⟶ Z.1} {l : Z.1 ⟶ T.1} {fg : X.1 ⟶ Z.1} {gl : Y.1 ⟶ T.1} {e : X.1 ⟶ T.1}
    (c₃ : Path.Homotopic.Quotient fg (f ≫ g)) (c₀ : Path.Homotopic.Quotient gl (g ≫ l))
    (c₁ : Path.Homotopic.Quotient e (fg ≫ l)) (c₂ : Path.Homotopic.Quotient e (f ≫ gl))
    (hc : c₁.trans (classComp c₃ (.refl l)) =
      (c₂.trans (classComp (.refl f) c₀)).cast rfl (Category.assoc f g l))
    (x : (V.obj X).total) :
    cellApp (G.mixCell b' b'' c₁) x ≫
        (PrOp.Fam.Hom.functor (G.mixRead b'' l)).map (cellApp (G.mixCell b b' c₃) x) =
      cellApp (G.mixCell b b'' c₂) x ≫
        cellApp (G.mixCell b' b'' c₀) ((PrOp.Fam.Hom.functor (G.mixRead b f)).obj x) := by
  have h : G.mixCell b' b'' c₁ ≫ whiskerRight (G.mixCell b b' c₃) (G.mixRead b'' l) =
      (G.mixCell b b'' c₂ ≫ whiskerLeft (G.mixRead b f) (G.mixCell b' b'' c₀)) ≫
        eqToHom (Category.assoc _ _ _).symm := by
    let rf := G.mix b f
    let rl := G.mix b'' l
    refine (congrArg (G.mixCell b' b'' c₁ ≫ ·) (Reading.cell_whiskerRight
      (r := G.mix b' fg) (r' := rf ≫ G.mix b' g) c₃ rl).symm).trans ?_
    refine (Reading.cell_trans (G.mix b'' e) (G.mix b' fg ≫ rl) ((rf ≫ G.mix b' g) ≫ rl) c₁
      (classComp c₃ (.refl l))).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun u => (G.mixCell b b'' c₂ ≫ u) ≫ eqToHom _)
      (Reading.cell_whiskerLeft rf (r := G.mix b'' gl) (r' := G.mix b' g ≫ rl) c₀))
    refine Eq.trans ?_ (congrArg (· ≫ _)
      (Reading.cell_trans (G.mix b'' e) (rf ≫ G.mix b'' gl) (rf ≫ G.mix b' g ≫ rl) c₂
        (classComp (.refl f) c₀)))
    refine Eq.trans ?_ (Reading.cell_comp_eqToHom (G.mix b'' e) (Category.assoc rf _ _).symm _
      (Category.assoc _ _ _).symm).symm
    exact congrArg (Reading.cell _ _) hc
  have h' := congrArg (fun u => cellApp u x) h
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight,
    eqToHom_refl, Category.comp_id] at h'
  exact h'

/-! ### Simplices -/

variable {J : Type (w + 1)} [LinearOrder J]
  (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam U hC))
  (hS : ∀ i l, P ((S.obj i).2 l))

/-- The diagram of a simplex with marked vertices. -/
@[implicit_reducible] def mixData (ε : J → Bool) : OrderData k J where
  obj i := V.obj (vertexFam S hS i)
  map {i j} h := G.mixRead (X := vertexFam S hS i) (Y := vertexFam S hS j) (ε j)
    (pointHom S (CoherentNerve.edgePath i j h))
  cell {i j l} h h' := G.mixCell (Y := vertexFam S hS j) (ε j) (ε l) (triangleClass S h h')
  map_refl i := (congrArg (fun f => G.mixRead (X := vertexFam S hS i) (Y := vertexFam S hS i)
    (ε i) f) (pointHom_edgePath_self S i)).trans
      (congrArg Reading.read (G.mix_id (ε i) (vertexFam S hS i)))
  cell_refl_left {i j} h := by
    have hp : CoherentNerve.edgePath i j h =
        CoherentNerve.edgePath i i le_rfl ≫ CoherentNerve.edgePath i j h := by
      rw [CoherentNerve.edgePath_self, Category.id_comp]
    have he : pointHom S (CoherentNerve.edgePath i j h) =
        pointHom S (CoherentNerve.edgePath i i le_rfl) ≫
          pointHom S (CoherentNerve.edgePath i j h) := by
      rw [pointHom_edgePath_self, Category.id_comp]
    exact G.mixCell_unit_left _ _ (X := vertexFam S hS i) (pointHom_edgePath_self S i) he
      (triangleClass_of_eq S (le_refl i) h hp he) _
  cell_refl_right {i j} h := by
    have hp : CoherentNerve.edgePath i j h =
        CoherentNerve.edgePath i j h ≫ CoherentNerve.edgePath j j le_rfl := by
      rw [CoherentNerve.edgePath_self, Category.comp_id]
    have he : pointHom S (CoherentNerve.edgePath i j h) =
        pointHom S (CoherentNerve.edgePath i j h) ≫
          pointHom S (CoherentNerve.edgePath j j le_rfl) := by
      rw [pointHom_edgePath_self, Category.comp_id]
    exact G.mixCell_unit_right _ (Y := vertexFam S hS j) (pointHom_edgePath_self S j) he
      (triangleClass_of_eq S h (le_refl j) hp he) _
  cocycle {i j l m} h₁ h₂ h₃ x :=
    G.mixCell_cocycle (X := vertexFam S hS i) (Y := vertexFam S hS j) (Z := vertexFam S hS l)
      (T := vertexFam S hS m) (ε j) (ε l) (ε m) (triangleClass S h₁ h₂) (triangleClass S h₂ h₃)
      (triangleClass S (h₁.trans h₂) h₃) (triangleClass S h₁ (h₂.trans h₃))
      (triangleClass_cocycle S h₁ h₂ h₃) x

theorem mixData_congr {S' : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J)
    (OperadicNerve.Fam U hC)} (hS' : ∀ i l, P ((S'.obj i).2 l)) (h : S = S') {ε ε' : J → Bool}
    (hε : ε = ε') : G.mixData S hS ε = G.mixData S' hS' ε' := by
  subst h hε
  rfl

theorem mixData_comap {J' : Type (w + 1)} [LinearOrder J'] (f : J' →o J) (ε : J → Bool) :
    G.mixData ((SimplicialThickening.functor f).comp SSet S) (fun i l => hS ⟨f i.as⟩ l) (ε ∘ f) =
      (G.mixData S hS ε).comap f :=
  OrderData.ext_of_tri fun i j l h h' =>
    G.mixCell_congr rfl rfl (X := vertexFam S hS (f i)) (Y := vertexFam S hS (f j))
      (Z := vertexFam S hS (f l)) (pointHom_edgePath_comap S f h)
      (pointHom_edgePath_comap S f h') (pointHom_edgePath_comap S f (h.trans h'))
      (triangleClass_comap S f h h')

theorem mixData_false : G.mixData S hS (fun _ => false) = V.orderData S hS :=
  OrderData.ext_of_tri fun i j l h h' =>
    G.mixTri_false (X := vertexFam S hS i) (Y := vertexFam S hS j) (Z := vertexFam S hS l)
      (triangleClass S h h')

theorem mixData_true : G.mixData S hS (fun _ => true) = (strictify G).orderData S hS :=
  OrderData.ext_of_tri fun i j l h h' =>
    G.mixTri_true (X := vertexFam S hS i) (Y := vertexFam S hS j) (Z := vertexFam S hS l)
      (triangleClass S h h')

/-! ### The map on the cylinder -/

variable {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P ((OperadicNerve.family (j.app _ v)).2 l))

/-- The mark of the upper end of the interval. -/
def marks {n : ℕ} (t : (Δ[1] : SSet.{w + 2}) _⦋n⦌) (i : ULift.{w + 1} (Fin (n + 1))) : Bool :=
  decide (t i.down = 1)

/-- The map on the cylinder. -/
def cylinder : K ⊗ Δ[1] ⟶ PrOp.{w} k where
  app d := ↾fun p => OrderData.toFunctor (G.mixData (j.app d p.1)
    (mem_simplex (n := d.unop.len) j hj p.1) (marks (n := d.unop.len) p.2))
  naturality d d' g := by
    ext p
    obtain ⟨σ, t⟩ := p
    refine (congrArg OrderData.toFunctor ?_).trans (OrderData.toFunctor_comap _ _)
    exact (G.mixData_congr (j.app d' (K.map g σ))
      (mem_simplex (n := d'.unop.len) j hj (K.map g σ)) _ (NatTrans.naturality_apply j g σ)
      (ε := marks (n := d'.unop.len) ((Δ[1] : SSet.{w + 2}).map g t))
      (ε' := marks (n := d.unop.len) t ∘ g.unop.toOrderHom.uliftMap) (funext fun _ => rfl)).trans
      (G.mixData_comap (j.app d σ) (mem_simplex (n := d.unop.len) j hj σ)
        g.unop.toOrderHom.uliftMap _)

theorem ι₀_cylinder : SSet.ι₀ ≫ G.cylinder j hj = V.toMap j hj := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  exact congrArg OrderData.toFunctor
    ((G.mixData_congr _ _ _ rfl rfl).trans (G.mixData_false _ _))

theorem ι₁_cylinder : SSet.ι₁ ≫ G.cylinder j hj = (strictify G).toMap j hj := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  exact congrArg OrderData.toFunctor
    ((G.mixData_congr _ _ _ rfl rfl).trans (G.mixData_true _ _))

theorem cylinder_proj :
    G.cylinder j hj ≫ PrOp.proj k = fst K Δ[1] ≫ V.toMap j hj ≫ PrOp.proj k := by
  rw [V.toMap_proj]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i i' f => ?_
  refine Eq.trans ?_ (Eq.trans (Category.id_comp _) (Category.comp_id _)).symm
  exact (congrArg (PrOp.Fam.indexFunctor k).map (CellMap.underlying_toFunctor_map
    (G.mixData (j.app d p.1) (mem_simplex (n := d.unop.len) j hj p.1)
      (marks (n := d.unop.len) p.2)) (i := ULift.up i) (j := ULift.up i')
      (show i ≤ i' from leOfHom f))).trans (funext fun x => congrFun (G.index_mixRead _ _) x)

theorem isInvertibleTransformation_cylinder :
    IsInvertibleTransformation (G.cylinder j hj) := by
  intro v
  let S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 1)))
    (OperadicNerve.Fam U hC) := j.app _ v
  let X := vertexFam S (mem_simplex j hj v) ⟨0⟩
  refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (PrOp.vertex (V.obj X))) ?_
    (isInvertibleEdge_id _)
  refine (PrOp.σ_zero_vertex _).trans (OrderData.eq_edge_of_arr _ ?_).symm
  refine (congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 2)) =>
    D.arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)))
    (OrderData.ofFunctor_toFunctor (k := k) _)).trans ?_
  let h : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let g : ULift.{w + 1} (Fin 2) →o ULift.{w + 1} (Fin 1) := h.toOrderHom.uliftMap
  refine (congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 2)) =>
    D.arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)))
    (G.mixData_congr (j.app (op ⦋1⦌) (K.map h.op v)) (mem_simplex j hj (K.map h.op v))
      (S' := (SimplicialThickening.functor g).comp SSet S)
      (fun i l => mem_simplex j hj v ⟨g i.as⟩ l)
      (NatTrans.naturality_apply j h.op v)
      (ε := marks (n := 1) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) rfl)).trans ?_
  refine (Arr.mk_eq_iff rfl rfl).2 ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (congrArg (fun f => G.mixRead (X := X) (Y := X)
      (marks (n := 1) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{w + 2}) _⦋1⦌) ⟨1⟩) f)
    ((pointHom_edgePath_comap S g (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2))).trans
      (pointHom_edgePath_self S ⟨0⟩))).trans ?_
  exact congrArg Reading.read (G.mix_id
    (marks (n := 1) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{w + 2}) _⦋1⦌) ⟨1⟩) X)

/-- The map of the data and that of the data with the morphisms of a gauge as values are
naturally equivalent over finite pointed sets. -/
theorem areNaturallyEquivalentOver_toMap :
    AreNaturallyEquivalentOver (PrOp.proj.{w} k) (V.toMap j hj) ((strictify G).toMap j hj) :=
  have := PrOp.innerFibration_proj.{w} (k := k)
  areNaturallyEquivalentOver_of_transformation (G.cylinder j hj) (G.ι₀_cylinder j hj)
    (G.ι₁_cylinder j hj) (G.cylinder_proj j hj) (G.isInvertibleTransformation_cylinder j hj)

end Gauge

end FamPseudo

end FactorizationHomology.Bridge

end
