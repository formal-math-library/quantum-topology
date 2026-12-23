/-
The map of strictified data is a replacement of edges of the map of the data.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.GaugeReadings
import Canon.Lemmas.PrOperad.CellMap.EdgeGauge

/-!
# Strictified data as a replacement

* `FamPseudo.edgePresentation`: the morphism of families at an edge.
* `FamPseudo.Gauge.strictify_triangleCell`: the isomorphisms of the strictified data.
* `FamPseudo.Gauge.replace_edgeReplacement`: the map of the strictified data is a replacement.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

namespace CellMap

/-- An isomorphism read at equal morphisms. -/
def castRead {A B A' B' X Y : PrOp.Fam.{w} k} {u : A ⟶ B} {v : A' ⟶ B'} {u₀ v₀ : X ⟶ Y}
    (hA : A' = A) (hB : B' = B) (hu : (⟨A, B, u⟩ : Arr k) = ⟨X, Y, u₀⟩)
    (hv : (⟨A', B', v⟩ : Arr k) = ⟨X, Y, v₀⟩) (a : v₀ ⟶ u₀) :
    (readHom hA hB).obj v ⟶ u := by
  cases hu
  cases hv
  exact a

/-- Conjugating by read isomorphisms gives the triangle at the equal morphisms. -/
theorem tri_castRead {A B D A' B' D' X Y Z : PrOp.Fam.{w} k} {p : A ⟶ B} {q : B ⟶ D} {r : A ⟶ D}
    {c : r ⟶ p ≫ q} {p' : A' ⟶ B'} {q' : B' ⟶ D'} {r' : A' ⟶ D'} {c' : r' ⟶ p' ≫ q'}
    {p₀ p₁ : X ⟶ Y} {q₀ q₁ : Y ⟶ Z} {r₀ r₁ : X ⟶ Z} {c₀ : r₀ ⟶ p₀ ≫ q₀} {c₁ : r₁ ⟶ p₁ ≫ q₁}
    (hA : A' = A) (hB : B' = B) (hD : D' = D)
    (hp : (⟨A, B, p⟩ : Arr k) = ⟨X, Y, p₀⟩) (hp' : (⟨A', B', p'⟩ : Arr k) = ⟨X, Y, p₁⟩)
    (hq : (⟨B, D, q⟩ : Arr k) = ⟨Y, Z, q₀⟩) (hq' : (⟨B', D', q'⟩ : Arr k) = ⟨Y, Z, q₁⟩)
    (hr : (⟨A, D, r⟩ : Arr k) = ⟨X, Z, r₀⟩) (hr' : (⟨A', D', r'⟩ : Arr k) = ⟨X, Z, r₁⟩)
    (h : (⟨A, B, D, p, q, r, c⟩ : Tri k) = ⟨X, Y, Z, p₀, q₀, r₀, c₀⟩)
    (h' : (⟨A', B', D', p', q', r', c'⟩ : Tri k) = ⟨X, Y, Z, p₁, q₁, r₁, c₁⟩)
    {a : p₁ ⟶ p₀} {b : q₁ ⟶ q₀} {e : r₁ ⟶ r₀}
    (hc : c₁ = e ≫ c₀ ≫ hcomp (Groupoid.inv a) (Groupoid.inv b)) :
    (⟨A, B, D, (readHom hA hB).obj p', (readHom hB hD).obj q', (readHom hA hD).obj r',
      castRead hA hD hr hr' e ≫ c ≫
        hcomp (Groupoid.inv (castRead hA hB hp hp' a))
          (Groupoid.inv (castRead hB hD hq hq' b))⟩ : Tri k) =
      ⟨A', B', D', p', q', r', c'⟩ := by
  cases h
  cases h'
  subst hc
  rfl

end CellMap

namespace FamPseudo

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {P : C → Prop}

/-- A morphism of families with the property, with its ends. -/
abbrev Presentation (P : C → Prop) (hC : ∀ X Y Z : C,
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (U : C ⥤ Type (w + 1)) : Type (w + 2) :=
  Σ X Y : FamIn U hC P, X.1 ⟶ Y.1

variable {J : Type (w + 1)} [LinearOrder J]

/-- The morphism of families between two vertices of a simplex. -/
abbrev presentation
    (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam U hC))
    (hS : ∀ i l, P ((S.obj i).2 l)) {i j : J} (h : i ≤ j) : Presentation P hC U :=
  ⟨vertexFam S hS i, vertexFam S hS j, pointHom S (CoherentNerve.edgePath i j h)⟩

theorem presentation_comap
    (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam U hC))
    (hS : ∀ i l, P ((S.obj i).2 l)) {J' : Type (w + 1)} [LinearOrder J'] (f : J' →o J)
    (T : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J') (OperadicNerve.Fam U hC))
    (hT : ∀ i l, P ((T.obj i).2 l)) (e : T = (SimplicialThickening.functor f).comp SSet S)
    {i j : J'} (h : i ≤ j) : presentation T hT h = presentation S hS (f.monotone h) := by
  subst e
  exact congrArg (fun t => (⟨vertexFam S hS (f i), vertexFam S hS (f j), t⟩ : Presentation P hC U))
    (pointHom_edgePath_comap S f h)

variable {V : FamPseudo k U hC P}

variable {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P ((OperadicNerve.family (j.app _ v)).2 l))

/-- The morphism of families at an edge. -/
abbrev edgePresentation (e : K _⦋1⦌) : Presentation P hC U :=
  presentation (j.app _ e) (mem_simplex j hj e)
    (show (⟨0⟩ : ULift.{w + 1} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le (1 : Fin 2))

theorem edgePresentation_eq {n : ℕ} (σ : K _⦋n⦌) (g : ⦋1⦌ ⟶ ⦋n⦌) {e : K _⦋1⦌}
    (he : K.map g.op σ = e) {a b : Fin (n + 1)} (ha : g.toOrderHom 0 = a)
    (hb : g.toOrderHom 1 = b) (hab : a ≤ b) :
    edgePresentation j hj e = presentation (j.app _ σ) (mem_simplex j hj σ)
      (show (⟨a⟩ : ULift.{w + 1} (Fin (n + 1))) ≤ ⟨b⟩ from hab) := by
  subst he ha hb
  exact presentation_comap _ (mem_simplex j hj σ) g.toOrderHom.uliftMap _ _
    (NatTrans.naturality_apply j g.op σ) _

variable (V) in
theorem tri_ofHom_toMap {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (CellMap.ofHom (V.toMap j hj)).tri t =
      (V.simplexData j hj t.simplex).tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) :=
  (tri_ofHom (V.toMap j hj) t).trans
    (congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 3)) =>
        D.tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩) (by decide : (0 : Fin 3) ≤ 1)
          (by decide : (1 : Fin 3) ≤ 2))
      (OrderData.ofFunctor_toFunctor (k := k) (V.simplexData j hj t.simplex)))

variable (V) in
theorem arr_ofHom_toMap {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    (⟨(CellMap.ofHom (V.toMap j hj)).obj a, (CellMap.ofHom (V.toMap j hj)).obj b,
        (CellMap.ofHom (V.toMap j hj)).map e⟩ : Arr k) =
      ⟨V.obj (edgePresentation j hj e.edge).1, V.obj (edgePresentation j hj e.edge).2.1,
        (V.val _ _).obj ⟨(edgePresentation j hj e.edge).2.2⟩⟩ :=
  (arr_imageHom (V.toMap j hj) e).trans
    (congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 2)) =>
        D.arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)))
      (OrderData.ofFunctor_toFunctor (k := k) (V.simplexData j hj e.edge)))

namespace Gauge

variable (G : V.Gauge)

/-- The isomorphism of the strictified data at a triangle is the conjugate one. -/
theorem strictify_triangleCell {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1}
    {e : X.1 ⟶ Z.1} (c : Path.Homotopic.Quotient e (f ≫ g)) :
    (strictify G).triangleCell c =
      Groupoid.inv (G.iso e) ≫ V.triangleCell c ≫
        hcomp (Groupoid.inv (Groupoid.inv (G.iso f))) (Groupoid.inv (Groupoid.inv (G.iso g))) := by
  have hcast : (strictify G).triangleCell c =
      Reading.cell (G.reading e) (G.reading f ≫ G.reading g) c :=
    (Reading.cell_trans (G.reading e) (G.reading (f ≫ g)) (G.reading f ≫ G.reading g) c
      (.refl _)).symm.trans
      (congrArg (Reading.cell (G.reading e) (G.reading f ≫ G.reading g))
        (Path.Homotopic.Quotient.trans_refl c))
  have hii : ∀ {A B : PrOp.Fam.{w} k} {u v : A ⟶ B} (a : u ⟶ v),
      Groupoid.inv (Groupoid.inv a) = a := fun a => by simp
  rw [hcast, hii, hii, triangleCell, Category.assoc]
  rfl

/-- Conjugation at presentations equal to those of a triangle. -/
theorem tri_conj {A B D A' B' D' : PrOp.Fam.{w} k} {p : A ⟶ B} {q : B ⟶ D} {r : A ⟶ D}
    {c : r ⟶ p ≫ q} {p' : A' ⟶ B'} {q' : B' ⟶ D'} {r' : A' ⟶ D'} {c' : r' ⟶ p' ≫ q'}
    {P₀ P₁ P₂ : Presentation P hC U} {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1}
    {h : X.1 ⟶ Z.1} (hA : A' = A) (hB : B' = B) (hD : D' = D) (e₀ : P₀ = ⟨X, Y, f⟩)
    (e₁ : P₁ = ⟨Y, Z, g⟩) (e₂ : P₂ = ⟨X, Z, h⟩)
    (u₀ : (⟨A, B, p⟩ : Arr k) = ⟨V.obj P₀.1, V.obj P₀.2.1, (V.val P₀.1 P₀.2.1).obj ⟨P₀.2.2⟩⟩)
    (v₀ : (⟨A', B', p'⟩ : Arr k) = ⟨V.obj P₀.1, V.obj P₀.2.1, G.read P₀.2.2⟩)
    (u₁ : (⟨B, D, q⟩ : Arr k) = ⟨V.obj P₁.1, V.obj P₁.2.1, (V.val P₁.1 P₁.2.1).obj ⟨P₁.2.2⟩⟩)
    (v₁ : (⟨B', D', q'⟩ : Arr k) = ⟨V.obj P₁.1, V.obj P₁.2.1, G.read P₁.2.2⟩)
    (u₂ : (⟨A, D, r⟩ : Arr k) = ⟨V.obj P₂.1, V.obj P₂.2.1, (V.val P₂.1 P₂.2.1).obj ⟨P₂.2.2⟩⟩)
    (v₂ : (⟨A', D', r'⟩ : Arr k) = ⟨V.obj P₂.1, V.obj P₂.2.1, G.read P₂.2.2⟩)
    (cl : Path.Homotopic.Quotient h (f ≫ g))
    (htri : (⟨A, B, D, p, q, r, c⟩ : Tri k) = ⟨V.obj X, V.obj Y, V.obj Z, (V.val X Y).obj ⟨f⟩,
      (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨h⟩, V.triangleCell cl⟩)
    (htri' : (⟨A', B', D', p', q', r', c'⟩ : Tri k) = ⟨V.obj X, V.obj Y, V.obj Z,
      G.read f, G.read g, G.read h, (strictify G).triangleCell cl⟩) :
    (⟨A, B, D, (CellMap.readHom hA hB).obj p', (CellMap.readHom hB hD).obj q',
      (CellMap.readHom hA hD).obj r',
      CellMap.castRead hA hD u₂ v₂ (Groupoid.inv (G.iso P₂.2.2)) ≫ c ≫
        hcomp (Groupoid.inv (CellMap.castRead hA hB u₀ v₀ (Groupoid.inv (G.iso P₀.2.2))))
          (Groupoid.inv (CellMap.castRead hB hD u₁ v₁ (Groupoid.inv (G.iso P₁.2.2))))⟩ : Tri k) =
      ⟨A', B', D', p', q', r', c'⟩ := by
  subst e₀ e₁ e₂
  exact CellMap.tri_castRead hA hB hD u₀ v₀ u₁ v₁ u₂ v₂ htri htri' (G.strictify_triangleCell cl)

theorem obj_ofHom_strictify (a : K _⦋0⦌) :
    (CellMap.ofHom ((strictify G).toMap j hj)).obj a = (CellMap.ofHom (V.toMap j hj)).obj a :=
  (congrArg Arr.src ((strictify G).arr_ofHom_toMap j hj (SSet.Edge.id a))).trans
    (congrArg Arr.src (V.arr_ofHom_toMap j hj (SSet.Edge.id a))).symm

/-- The replacement at an edge. -/
def edgeReplacement {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    (CellMap.ofHom (V.toMap j hj)).Replacement e :=
  ⟨(CellMap.readHom (G.obj_ofHom_strictify j hj a) (G.obj_ofHom_strictify j hj b)).obj
      ((CellMap.ofHom ((strictify G).toMap j hj)).map e),
    CellMap.castRead _ _ (V.arr_ofHom_toMap j hj e) ((strictify G).arr_ofHom_toMap j hj e)
      (Groupoid.inv (G.iso (edgePresentation j hj e.edge).2.2))⟩

theorem isTrivial_edgeReplacement_id (a : K _⦋0⦌) :
    (G.edgeReplacement j hj (SSet.Edge.id a)).IsTrivial := by
  have key : ∀ {A A' : PrOp.Fam.{w} k} {u : A ⟶ A} {v : A' ⟶ A'} (p : Presentation P hC U)
      (hA : A' = A) (_ : ∃ X : FamIn U hC P, p = ⟨X, X, 𝟙 X.1⟩)
      (hu : (⟨A, A, u⟩ : Arr k) = ⟨V.obj p.1, V.obj p.2.1, (V.val p.1 p.2.1).obj ⟨p.2.2⟩⟩)
      (hv : (⟨A', A', v⟩ : Arr k) =
        ⟨V.obj p.1, V.obj p.2.1, G.read p.2.2⟩),
      ∃ h : (CellMap.readHom hA hA).obj v = u,
        CellMap.castRead hA hA hu hv (Groupoid.inv (G.iso p.2.2)) = eqToHom h := by
    rintro A A' u v _ hA ⟨X, rfl⟩ hu hv
    cases hu
    cases hv
    refine ⟨(G.read_id X).trans (V.val_id X).symm, ?_⟩
    change Groupoid.inv (G.iso (𝟙 X.1)) = eqToHom _
    rw [G.iso_id]
    exact CellMap.inv_eqToHom _
  have hp : ∃ X : FamIn U hC P, edgePresentation j hj (SSet.Edge.id a).edge = ⟨X, X, 𝟙 X.1⟩ := by
    refine ⟨vertexFam (j.app _ a) (mem_simplex j hj a) ⟨0⟩, ?_⟩
    refine (edgePresentation_eq j hj a (SimplexCategory.σ (0 : Fin 1)) rfl (a := 0) (b := 0) rfl
      rfl le_rfl).trans ?_
    exact congrArg (fun t => (⟨_, _, t⟩ : Presentation P hC U)) (pointHom_edgePath_self _ _)
  exact key _ (G.obj_ofHom_strictify j hj a) hp _ _

/-- The map of the strictified data is a replacement of the map of the data. -/
theorem replace_edgeReplacement :
    (CellMap.ofHom (V.toMap j hj)).replace (fun e => (G.edgeReplacement j hj e).1)
        (fun e => (G.edgeReplacement j hj e).2)
        (fun a => (G.isTrivial_edgeReplacement_id j hj a).choose.trans
          ((CellMap.ofHom (V.toMap j hj)).map_id a))
        (fun a => (G.isTrivial_edgeReplacement_id j hj a).choose_spec) =
      CellMap.ofHom ((strictify G).toMap j hj) := by
  refine CellMap.ext_of_tri fun {a b c e₀₁ e₁₂ e₀₂} t => ?_
  let S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
    (OperadicNerve.Fam U hC) := j.app _ t.simplex
  let hS := mem_simplex j hj t.simplex
  have h₀₁ : (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ := (by decide : (0 : Fin 3) ≤ 1)
  have h₁₂ : (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ := (by decide : (1 : Fin 3) ≤ 2)
  have p₀₁ : edgePresentation j hj e₀₁.edge = presentation S hS h₀₁ :=
    edgePresentation_eq j hj t.simplex (SimplexCategory.δ 2) t.d₂ (a := 0) (b := 1) rfl rfl
      (by decide)
  have p₁₂ : edgePresentation j hj e₁₂.edge = presentation S hS h₁₂ :=
    edgePresentation_eq j hj t.simplex (SimplexCategory.δ 0) t.d₀ (a := 1) (b := 2) rfl rfl
      (by decide)
  have p₀₂ : edgePresentation j hj e₀₂.edge = presentation S hS (h₀₁.trans h₁₂) :=
    edgePresentation_eq j hj t.simplex (SimplexCategory.δ 1) t.d₁ (a := 0) (b := 2) rfl rfl
      (by decide)
  exact G.tri_conj (G.obj_ofHom_strictify j hj a) (G.obj_ofHom_strictify j hj b)
    (G.obj_ofHom_strictify j hj c) p₀₁ p₁₂ p₀₂ (V.arr_ofHom_toMap j hj e₀₁)
    ((strictify G).arr_ofHom_toMap j hj e₀₁) (V.arr_ofHom_toMap j hj e₁₂)
    ((strictify G).arr_ofHom_toMap j hj e₁₂) (V.arr_ofHom_toMap j hj e₀₂)
    ((strictify G).arr_ofHom_toMap j hj e₀₂) _ (V.tri_ofHom_toMap j hj t)
    ((strictify G).tri_ofHom_toMap j hj t)

end Gauge

end FamPseudo

end FactorizationHomology.Bridge

end
