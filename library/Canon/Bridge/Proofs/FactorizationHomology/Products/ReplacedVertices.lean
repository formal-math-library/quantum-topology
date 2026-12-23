/-
Replacing the families at some vertices of a map to the locally presentable linear categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.UniversalEdges
import Canon.Lemmas.PrOperad.CellMap.Transport
import Canon.Lemmas.PrOperad.Member

/-!
# Other values at some vertices

* `FactorizationHomology.Bridge.isEquiv_of_isUniversalHom`: a morphism with universal coordinates
  and a bijective map of indices is an equivalence.
* `FactorizationHomology.Bridge.CellMap.exists_replaced_vertices`: a map may be changed by a natural
  equivalence to have given equivalent values at some vertices.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}

theorem exists_inverse_of_isUniversalHom {e : X ⟶ Y} (he : IsUniversalHom e)
    (σ : Fin X.1 ≃ Fin Y.1) (hσ : ∀ i, Hom.index e i = some (σ i)) :
    ∃ g : Y ⟶ X, (∀ j, Hom.index g j = some (σ.symm j)) ∧ Nonempty (e ≫ g ⟶ 𝟙 X) := by
  obtain ⟨g, hg, ⟨a⟩⟩ := he.exists_comp_iso (𝟙 X) (fun j => some (σ.symm j)) (funext fun i => by
    rw [hσ]
    exact (congrArg some (σ.symm_apply_apply i)).symm)
  refine ⟨g, congrFun hg, ⟨Hom.homMk (fst_eq_of_index_eq (funext fun i => ?_)) a⟩⟩
  rw [Hom.index_comp, hσ]
  exact (congrFun hg (σ i)).trans (congrArg some (σ.symm_apply_apply i))

/-- **A morphism with universal coordinates and a bijective map of indices is an equivalence.** -/
theorem isEquiv_of_isUniversalHom {e : X ⟶ Y} (he : IsUniversalHom e) (σ : Fin X.1 ≃ Fin Y.1)
    (hσ : ∀ i, Hom.index e i = some (σ i)) : IsEquiv e := by
  obtain ⟨g, hg, ⟨a⟩⟩ := exists_inverse_of_isUniversalHom he σ hσ
  obtain ⟨e', -, ⟨b⟩⟩ := exists_inverse_of_isUniversalHom
    (isUniversalHom_of_cancel he isUniversalHom_id (Groupoid.inv a)) σ.symm hg
  have c : e ⟶ e' := Groupoid.inv (PrOp.Fam.whiskerLeft e b) ≫ PrOp.Fam.whiskerRight a e'
  exact ⟨g, ⟨a⟩, ⟨PrOp.Fam.whiskerLeft g c ≫ b⟩⟩

/-- A morphism of families whose components have universal coordinates has universal
coordinates. -/
theorem isUniversalHom_of_proj {e : X ⟶ Y} (h : ∀ j, IsUniversalHom (e ≫ Hom.proj Y j)) :
    IsUniversalHom e := fun j => by
  have key : ∀ p q : Fin X.1 → Prop, p = q →
      (∃ T : (∀ i : {i : Fin X.1 // p i}, (X.2 i.1).carrier) ⥤ (Y.2 j).carrier,
        IsUniversal (piTests fun i : {i : Fin X.1 // p i} => idTests (X.2 i.1))
            (idTests (Y.2 j)) T ∧
          Hom.functor e ⋙ Pi.eval (fun j => Y.cat j) j =
            Pi.comap (fun i => X.cat i) Subtype.val ⋙ T) →
      ∃ T : (∀ i : {i : Fin X.1 // q i}, (X.2 i.1).carrier) ⥤ (Y.2 j).carrier,
        IsUniversal (piTests fun i : {i : Fin X.1 // q i} => idTests (X.2 i.1))
            (idTests (Y.2 j)) T ∧
          Hom.functor e ⋙ Pi.eval (fun j => Y.cat j) j =
            Pi.comap (fun i => X.cat i) Subtype.val ⋙ T := by
    rintro _ _ rfl h
    exact h
  exact key _ _ (funext fun i => propext (Hom.index_eq_some_iff e i j).symm) (h j 0)

/-- A dependent function with given values along an injective map. -/
theorem exists_extend_of_injective {α ι : Type*} {P : α → Type*} {s : ι → α}
    (hs : Function.Injective s) (g : ∀ i, P (s i)) (d : ∀ a, P a) :
    ∃ F : ∀ a, P a, ∀ i, F (s i) = g i := by
  classical
  refine ⟨fun a => if h : ∃ i, s i = a then h.choose_spec ▸ g h.choose else d a, fun i => ?_⟩
  have h : ∃ j, s j = s i := ⟨i, rfl⟩
  have key : ∀ j (e : s j = s i), (e ▸ g j : P (s i)) = g i := by
    intro j e
    obtain rfl := hs e
    rfl
  exact (dif_pos h).trans (key _ _)

namespace CellMap

/-- An equivalence of a family over the identity of the indices. -/
def IsOverEquiv (L : X ⟶ Y) : Prop :=
  IsEquiv L ∧ ∃ h : (PrOp.Fam.indexFunctor k).obj X = (PrOp.Fam.indexFunctor k).obj Y,
    (PrOp.Fam.indexFunctor k).map L = eqToHom h

theorem IsOverEquiv.exists_index {L : X ⟶ Y} (h : IsOverEquiv L) :
    ∃ h : X.1 = Y.1, ∀ i, Hom.index L i = some (Fin.cast h i) := by
  obtain ⟨-, h, e⟩ := h
  obtain ⟨n, C⟩ := X
  obtain ⟨m, D⟩ := Y
  obtain rfl : n = m := congrArg FinPtd.card h
  exact ⟨rfl, congrFun e⟩

/-- The equivalence with given components that have universal coordinates. -/
theorem exists_isOverEquiv (hXY : X.1 = Y.1) (g : ∀ j, X ⟶ single (Y.2 j))
    (hg : ∀ j i, Hom.index (g j) i = some 0 ↔ i.val = j.val) (hu : ∀ j, IsUniversalHom (g j)) :
    ∃ L : X ⟶ Y, IsOverEquiv L ∧ ∀ j, L ≫ Hom.proj Y j = g j := by
  have hf : ∀ i j j', Hom.index (g j) i = some 0 → Hom.index (g j') i = some 0 → j = j' :=
    fun i j j' h h' => Fin.ext (((hg j i).1 h).symm.trans ((hg j' i).1 h'))
  have hp := Hom.tuple_comp_proj hf
  have hi : ∀ i, Hom.index (Hom.tuple g hf) i = some (Fin.cast hXY i) := fun i =>
    (tupleIndex_eq_some_iff hf).2 ((hg _ i).2 rfl)
  refine ⟨Hom.tuple g hf, ⟨isEquiv_of_isUniversalHom
    (isUniversalHom_of_proj fun j => (hp j).symm ▸ hu j) (finCongr hXY) hi, ?_⟩, hp⟩
  generalize Hom.tuple g hf = L at hi
  clear hp hf hu hg g
  obtain ⟨n, C⟩ := X
  obtain ⟨m, D⟩ := Y
  obtain rfl : n = m := hXY
  exact ⟨rfl, funext hi⟩

/-- **Other values at some vertices.**  A map is naturally equivalent over pointed finite sets to
one with given values at some vertices that are equivalent to the old ones, and with corresponding
morphisms on the edges between them. -/
theorem exists_replaced_vertices {K : SSet.{w + 2}} (F : K ⟶ PrOp.{w} k) {ι : Type}
    {v : ι → K _⦋0⦌} (hv : Function.Injective v) {Z : ι → PrOp.Fam.{w} k}
    (L : ∀ i, (ofHom F).obj (v i) ⟶ Z i) (hL : ∀ i, IsOverEquiv (L i)) :
    ∃ F', AreNaturallyEquivalentOver (PrOp.proj.{w} k) F F' ∧
      ∀ {i j} (e : SSet.Edge (v i) (v j)), ∃ f : Z i ⟶ Z j, F'.app _ e.edge = PrOp.edge f ∧
        Nonempty (L i ≫ f ⟶ (ofHom F).map e ≫ L j) := by
  let D := ofHom F
  let P (a : K _⦋0⦌) : Type _ := {p : Σ Z : PrOp.Fam.{w} k, D.obj a ⟶ Z // IsOverEquiv p.2}
  obtain ⟨l, hl⟩ := exists_extend_of_injective (P := P) hv (fun i => ⟨⟨Z i, L i⟩, hL i⟩)
    fun a => ⟨⟨D.obj a, 𝟙 _⟩, isEquiv_id _, rfl, (PrOp.Fam.indexFunctor k).map_id _⟩
  let Q (t : Σ a b : K _⦋0⦌, SSet.Edge a b) : Type _ :=
    Σ m : (l t.1).1.1 ⟶ (l t.2.1).1.1, ((l t.1).1.2 ≫ m ⟶ D.map t.2.2 ≫ (l t.2.1).1.2)
  have hid (a : K _⦋0⦌) : (l a).1.2 ≫ 𝟙 _ = D.map (SSet.Edge.id a) ≫ (l a).1.2 := by
    rw [D.map_id, Category.comp_id, Category.id_comp]
  choose M hM using fun a => (l a).2.1
  obtain ⟨G, hG⟩ := exists_extend_of_injective (P := Q)
    (s := fun a : K _⦋0⦌ => (⟨a, a, SSet.Edge.id a⟩ : Σ a b : K _⦋0⦌, SSet.Edge a b))
    (fun a b h => congrArg Sigma.fst h) (fun a => ⟨𝟙 _, eqToHom (hid a)⟩) fun t =>
      ⟨M t.1 ≫ D.map t.2.2 ≫ (l t.2.1).1.2, eqToHom (Category.assoc _ _ _).symm ≫
        PrOp.Fam.whiskerRight (hM t.1).1.some _ ≫ eqToHom (Category.id_comp _)⟩
  have hG' (a : K _⦋0⦌) : (G ⟨a, a, SSet.Edge.id a⟩).1 = 𝟙 _ ∧
      ∃ h, (G ⟨a, a, SSet.Edge.id a⟩).2 = eqToHom h := by
    rw [hG a]
    exact ⟨rfl, hid a, rfl⟩
  let T : D.Transport :=
    { fam := fun a => (l a).1.1
      lift := fun a => (l a).1.2
      isEquiv := fun a => (l a).2.1
      map := fun {a b} e => (G ⟨a, b, e⟩).1
      iso := fun {a b} e => (G ⟨a, b, e⟩).2
      map_id := fun a => (hG' a).1
      iso_id := fun a => (hG' a).2 }
  have hT : T.IsOver := fun a => (l a).2.2
  refine ⟨T.toCellMap.toHom, toHom_ofHom F ▸ hT.areNaturallyEquivalentOver, fun {i j} e => ?_⟩
  have key : ∀ (p : P (v i)) (q : P (v j)), l (v i) = p → l (v j) = q →
      ∃ f : p.1.1 ⟶ q.1.1, T.toCellMap.toHom.app _ e.edge = PrOp.edge f ∧
        Nonempty (p.1.2 ≫ f ⟶ D.map e ≫ q.1.2) := by
    rintro _ _ rfl rfl
    exact ⟨T.map e, T.toCellMap.toHom_app_edge e, ⟨T.iso e⟩⟩
  exact key _ _ (hl i) (hl j)

end CellMap

end FactorizationHomology.Bridge

end
