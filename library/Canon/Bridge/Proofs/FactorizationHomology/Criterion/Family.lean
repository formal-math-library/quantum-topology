/-
Cocones parametrised by the simplices of a second simplicial set.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.EdgeCocone

/-!
# Families of cocones

Data between data on `K` and data on `W`, pulled back to `K ⊗ W`, amount to a family of cocones
indexed by `W`: a cocone at every vertex, an isomorphism of cocones at every edge and one
equation at every triangle.

* `FactorizationHomology.Bridge.CoconeFamily P V`: these families, with their restriction
  `CoconeFamily.comap`;
* `CoconeFamily.transf`: the data between the two pullbacks that a family gives;
* `Transf.family`: the family of data between the pullbacks, and `Transf.transf_family`.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {K W W' : SSet.{w + 2}}

/-- The edge of a product given by two edges. -/
def prodEdge {a b : K _⦋0⦌} {v v' : W _⦋0⦌} (e : SSet.Edge a b) (f : SSet.Edge v v') :
    SSet.Edge (X := K ⊗ W) ((a, v) : (K ⊗ W) _⦋0⦌) ((b, v') : (K ⊗ W) _⦋0⦌) :=
  SSet.Edge.mk ((e.edge, f.edge) : (K ⊗ W).obj (op ⦋1⦌)) (Prod.ext e.src_eq f.src_eq)
    (Prod.ext e.tgt_eq f.tgt_eq)

/-- The triangle of a product given by two triangles. -/
def prodTri {a b c : K _⦋0⦌} {u v v' : W _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} {f₀₁ : SSet.Edge u v} {f₁₂ : SSet.Edge v v'} {f₀₂ : SSet.Edge u v'}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (s : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂) :
    SSet.Edge.CompStruct (prodEdge e₀₁ f₀₁) (prodEdge e₁₂ f₁₂) (prodEdge e₀₂ f₀₂) :=
  SSet.Edge.CompStruct.mk ((t.simplex, s.simplex) : (K ⊗ W).obj (op ⦋2⦌))
    (Prod.ext t.d₂ s.d₂) (Prod.ext t.d₀ s.d₀) (Prod.ext t.d₁ s.d₁)

/-! ### Equations of isomorphisms with identity sides -/

theorem slice_comp_aux {X Y Z E : PrOp.Fam.{w} k} {f₀₁ : X ⟶ Y} {f₁₂ : Y ⟶ Z} {f₀₂ : X ⟶ Z}
    (p : f₀₂ ⟶ f₀₁ ≫ f₁₂) {La : X ⟶ E} {Lb : Y ⟶ E} {Lc : Z ⟶ E} {u : E ⟶ E} (hu : u = 𝟙 E)
    {vc : u ⟶ u ≫ u} (hv : ∃ h, vc = eqToHom h) (n₀₂ : La ≫ u ⟶ f₀₂ ≫ Lc)
    (n₀₁ : La ≫ u ⟶ f₀₁ ≫ Lb) (n₁₂ : Lb ≫ u ⟶ f₁₂ ≫ Lc) (x : X.total)
    (h : cellApp n₀₂ x ≫ (Hom.functor Lc).map (cellApp p x) =
      cellApp vc ((Hom.functor La).obj x) ≫ (Hom.functor u).map (cellApp n₀₁ x) ≫
        cellApp n₁₂ ((Hom.functor f₀₁).obj x)) (ha : La = La ≫ u) (hb : Lb = Lb ≫ u) :
    cellApp (eqToHom ha ≫ n₀₁) x ≫
        cellApp (eqToHom hb ≫ n₁₂) ((Hom.functor f₀₁).obj x) =
      cellApp (eqToHom ha ≫ n₀₂) x ≫ (Hom.functor Lc).map (cellApp p x) := by
  subst hu
  obtain ⟨e, rfl⟩ := hv
  change (𝟙 _ ≫ cellApp n₀₁ x) ≫ 𝟙 _ ≫ cellApp n₁₂ _ = (𝟙 _ ≫ cellApp n₀₂ x) ≫ _
  exact (congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.id_comp _)).trans
    (((Category.id_comp _).symm.trans h.symm).trans
      (congrArg (· ≫ _) (Category.id_comp _)).symm)

theorem nat_eq_aux {X Y Z E : PrOp.Fam.{w} k} {f : X ⟶ Y} {i : Y ⟶ Y} (hi : i = 𝟙 Y)
    {La : X ⟶ Z} {Lb : Y ⟶ Z} {L' : Y ⟶ E} {u : Z ⟶ Z} (hu : u = 𝟙 Z) {M : Z ⟶ E}
    {p : f ⟶ f ≫ i} (hp : ∃ h, p = eqToHom h) {vc : M ⟶ u ≫ M} (hv : ∃ h, vc = eqToHom h)
    (n : La ≫ M ⟶ f ≫ L') (c : La ≫ u ⟶ f ≫ Lb) (ν : Lb ≫ M ⟶ i ≫ L')
    (h : ∀ x, cellApp n x ≫ (Hom.functor L').map (cellApp p x) =
      cellApp vc ((Hom.functor La).obj x) ≫ (Hom.functor M).map (cellApp c x) ≫
        cellApp ν ((Hom.functor f).obj x)) (ha : La = La ≫ u) (hb : i ≫ L' = L') :
    n = PrOp.Fam.whiskerRight (eqToHom ha ≫ c) M ≫
      PrOp.Fam.whiskerLeft f (ν ≫ eqToHom hb) := by
  subst hi hu
  obtain ⟨e, rfl⟩ := hp
  obtain ⟨e', rfl⟩ := hv
  refine cell_ext fun x => ?_
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight]
  change cellApp n x = (Hom.functor M).map (𝟙 _ ≫ cellApp c x) ≫ cellApp ν _ ≫ 𝟙 _
  refine ((Category.comp_id _).symm.trans
    ((congrArg (cellApp n x ≫ ·) ((Hom.functor L').map_id _)).symm.trans (h x))).trans ?_
  exact (Category.id_comp _).trans (congrArg₂ (· ≫ ·)
    (congrArg (Hom.functor M).map (Category.id_comp _)).symm (Category.comp_id _).symm)

theorem nat_eq_aux' {X Y Z E : PrOp.Fam.{w} k} {f : X ⟶ Y} {i : X ⟶ X} (hi : i = 𝟙 X)
    {La : X ⟶ Z} {M : Z ⟶ E} {L'a : X ⟶ E} {L'b : Y ⟶ E} {u : E ⟶ E} (hu : u = 𝟙 E)
    {p : f ⟶ i ≫ f} (hp : ∃ h, p = eqToHom h) {vc : M ⟶ M ≫ u} (hv : ∃ h, vc = eqToHom h)
    (n : La ≫ M ⟶ f ≫ L'b) (ν : La ≫ M ⟶ i ≫ L'a) (c : L'a ≫ u ⟶ f ≫ L'b)
    (h : ∀ x, cellApp n x ≫ (Hom.functor L'b).map (cellApp p x) =
      cellApp vc ((Hom.functor La).obj x) ≫ (Hom.functor u).map (cellApp ν x) ≫
        cellApp c ((Hom.functor i).obj x)) (ha : L'a = L'a ≫ u) (hb : i ≫ L'a = L'a) :
    n = (ν ≫ eqToHom hb) ≫ eqToHom ha ≫ c := by
  subst hi hu
  obtain ⟨e, rfl⟩ := hp
  obtain ⟨e', rfl⟩ := hv
  refine cell_ext fun x => ?_
  change cellApp n x = (cellApp ν x ≫ 𝟙 _) ≫ 𝟙 _ ≫ cellApp c x
  refine ((Category.comp_id _).symm.trans
    ((congrArg (cellApp n x ≫ ·) ((Hom.functor L'b).map_id _)).symm.trans (h x))).trans ?_
  exact (Category.id_comp _).trans (congrArg₂ (· ≫ ·)
    (Category.comp_id _).symm (Category.id_comp _).symm)

theorem comp_nu_aux {X Z₀ Z₁ Z₂ : PrOp.Fam.{w} k} {i : X ⟶ X} (hi : i = 𝟙 X) {p : i ⟶ i ≫ i}
    (hp : ∃ h, p = eqToHom h) {L₀ : X ⟶ Z₀} {L₁ : X ⟶ Z₁} {L₂ : X ⟶ Z₂} {M₀₁ : Z₀ ⟶ Z₁}
    {M₁₂ : Z₁ ⟶ Z₂} {M₀₂ : Z₀ ⟶ Z₂} (C : M₀₂ ⟶ M₀₁ ≫ M₁₂) (n₀₂ : L₀ ≫ M₀₂ ⟶ i ≫ L₂)
    (n₀₁ : L₀ ≫ M₀₁ ⟶ i ≫ L₁) (n₁₂ : L₁ ≫ M₁₂ ⟶ i ≫ L₂)
    (h : ∀ x, cellApp n₀₂ x ≫ (Hom.functor L₂).map (cellApp p x) =
      cellApp C ((Hom.functor L₀).obj x) ≫ (Hom.functor M₁₂).map (cellApp n₀₁ x) ≫
        cellApp n₁₂ ((Hom.functor i).obj x)) (h₁ : i ≫ L₁ = L₁) (h₂ : i ≫ L₂ = L₂) :
    PrOp.Fam.whiskerLeft L₀ C ≫ PrOp.Fam.whiskerRight (n₀₁ ≫ eqToHom h₁) M₁₂ ≫
        (n₁₂ ≫ eqToHom h₂) = n₀₂ ≫ eqToHom h₂ := by
  subst hi
  obtain ⟨e, rfl⟩ := hp
  refine cell_ext fun x => ?_
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight]
  change cellApp C _ ≫ (Hom.functor M₁₂).map (cellApp n₀₁ x ≫ 𝟙 _) ≫ cellApp n₁₂ x ≫ 𝟙 _ =
    cellApp n₀₂ x ≫ 𝟙 _
  refine Eq.trans (congrArg (cellApp C _ ≫ ·) (congrArg₂ (· ≫ ·)
    (congrArg (Hom.functor M₁₂).map (Category.comp_id _)) (Category.comp_id _))) ?_
  exact (h x).symm.trans (congrArg (cellApp n₀₂ x ≫ ·) ((Hom.functor L₂).map_id _))

theorem comm_aux {X Y Z E : PrOp.Fam.{w} k} {f : X ⟶ Y} {La : X ⟶ Z} {Lb : Y ⟶ Z} {M : Z ⟶ E}
    {L'a : X ⟶ E} {L' : Y ⟶ E} {A : La ≫ M ⟶ L'a} {B : L'a ⟶ f ≫ L'} {c : La ⟶ f ≫ Lb}
    {ν : Lb ≫ M ⟶ L'}
    (h : A ≫ B = PrOp.Fam.whiskerRight c M ≫ PrOp.Fam.whiskerLeft f ν) (x : X.total) :
    cellApp A x ≫ cellApp B x =
      (Hom.functor M).map (cellApp c x) ≫ cellApp ν ((Hom.functor f).obj x) :=
  (congrArg (fun θ => cellApp θ x) h).trans
    (congrArg₂ (· ≫ ·) (cellApp_whiskerRight c M x) (cellApp_whiskerLeft f ν x))

/-- The equation of a triangle from the equation at its last vertex. -/
theorem transf_family_aux {A B₀ B₁ B₂ : Type*} [Category A] [Category B₀] [Category B₁]
    [Category B₂] {F₀₁ : B₀ ⥤ B₁} {F₁₂ : B₁ ⥤ B₂} {F₀₂ : B₀ ⥤ B₂} (C : F₀₂ ⟶ F₀₁ ⋙ F₁₂)
    {L₀ : A ⥤ B₀} {L₁ : A ⥤ B₁} {L₂ : A ⥤ B₂} (ν : L₀ ⋙ F₀₂ ⟶ L₂) {q r : A} (p : q ⟶ r)
    {y z : B₀} {z' : B₁} (c₀₂ : y ⟶ L₀.obj q) (c₀₁ : y ⟶ z) (c₁₂ : z ⟶ L₀.obj r)
    (hc : c₀₁ ≫ c₁₂ = c₀₂ ≫ L₀.map p) (ν₀₁ : F₀₁.obj z ⟶ z') (d₁₂ : z' ⟶ L₁.obj r)
    (νr : F₀₁.obj (L₀.obj r) ⟶ L₁.obj r) (hν : ν₀₁ ≫ d₁₂ = F₀₁.map c₁₂ ≫ νr)
    (ν₁₂ : F₁₂.obj (L₁.obj r) ⟶ L₂.obj r)
    (hr : C.app (L₀.obj r) ≫ F₁₂.map νr ≫ ν₁₂ = ν.app r) :
    (F₀₂.map c₀₂ ≫ ν.app q) ≫ L₂.map p =
      C.app y ≫ F₁₂.map (F₀₁.map c₀₁ ≫ ν₀₁) ≫ F₁₂.map d₁₂ ≫ ν₁₂ := by
  have h := ν.naturality p
  simp only [Functor.comp_obj, Functor.comp_map] at h
  rw [Category.assoc, ← h, ← Functor.map_comp_assoc, ← hc, ← hr, C.naturality_assoc,
    Functor.comp_map, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hν,
    F₀₁.map_comp, Category.assoc]

theorem Transf.heq_of_app {X : SSet.{w + 2}} {D D' : Fin 2 → CellMap k X} {τ : Transf D}
    {τ' : Transf D'} (h : D = D') (happ : ∀ a, τ.app a ≍ τ'.app a)
    (hnat : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b), τ.nat e ≍ τ'.nat e) : τ ≍ τ' := by
  subst h
  obtain ⟨app, nat, _⟩ := τ
  obtain ⟨app', nat', _⟩ := τ'
  obtain rfl : app = app' := funext fun a => eq_of_heq (happ a)
  obtain rfl : @nat = @nat' := by
    funext a b e
    exact eq_of_heq (hnat e)
  rfl

/-! ### Families of cocones -/

/-- A cocone at every vertex of `W`, an isomorphism of cocones at every edge and one equation at
every triangle. -/
structure CoconeFamily (P : CellMap k K) (V : CellMap k W) where
  /-- The cocone at a vertex. -/
  cone : ∀ v, EdgeCocone P (V.obj v)
  /-- The isomorphism at an edge. -/
  nu : ∀ {v v' : W _⦋0⦌} (f : SSet.Edge v v') (a : K _⦋0⦌),
    (cone v).leg a ≫ V.map f ⟶ (cone v').leg a
  comm : ∀ {v v' : W _⦋0⦌} (f : SSet.Edge v v') {a b : K _⦋0⦌} (e : SSet.Edge a b)
    (x : (P.obj a).total),
    cellApp (nu f a) x ≫ cellApp ((cone v').cell e) x =
      (Hom.functor (V.map f)).map (cellApp ((cone v).cell e) x) ≫
        cellApp (nu f b) ((Hom.functor (P.map e)).obj x)
  comp_nu : ∀ {v₀ v₁ v₂ : W _⦋0⦌} {f₀₁ : SSet.Edge v₀ v₁} {f₁₂ : SSet.Edge v₁ v₂}
    {f₀₂ : SSet.Edge v₀ v₂} (s : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂) (a : K _⦋0⦌),
    PrOp.Fam.whiskerLeft ((cone v₀).leg a) (V.cell s) ≫
      PrOp.Fam.whiskerRight (nu f₀₁ a) (V.map f₁₂) ≫ nu f₁₂ a = nu f₀₂ a

namespace CoconeFamily

variable {P : CellMap k K} {V : CellMap k W} (D : CoconeFamily P V)

/-- The family along a map. -/
def comap (g : W' ⟶ W) : CoconeFamily P (V.comap g) where
  cone v := D.cone (g.app _ v)
  nu f a := D.nu (f.map g) a
  comm f := D.comm (f.map g)
  comp_nu s := D.comp_nu (s.map g)

theorem cellApp_comp_nu {v₀ v₁ v₂ : W _⦋0⦌} {f₀₁ : SSet.Edge v₀ v₁} {f₁₂ : SSet.Edge v₁ v₂}
    {f₀₂ : SSet.Edge v₀ v₂} (s : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂) (a : K _⦋0⦌)
    (x : (P.obj a).total) :
    cellApp (V.cell s) ((Hom.functor ((D.cone v₀).leg a)).obj x) ≫
        (Hom.functor (V.map f₁₂)).map (cellApp (D.nu f₀₁ a) x) ≫ cellApp (D.nu f₁₂ a) x =
      cellApp (D.nu f₀₂ a) x := by
  have h := congrArg (fun θ => cellApp θ x) (D.comp_nu s a)
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight] at h
  exact h

/-- The isomorphism of the family at a pair of edges. -/
def natPair {a b : K _⦋0⦌} {v v' : W _⦋0⦌} (e : SSet.Edge a b) (f : SSet.Edge v v') :
    (D.cone v).leg a ≫ V.map f ⟶ P.map e ≫ (D.cone v').leg b :=
  PrOp.Fam.whiskerRight ((D.cone v).cell e) (V.map f) ≫
    PrOp.Fam.whiskerLeft (P.map e) (D.nu f b)

theorem natPair_comp {a b c : K _⦋0⦌} {u v v' : W _⦋0⦌} {e₀₁ : SSet.Edge a b}
    {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c} {f₀₁ : SSet.Edge u v} {f₁₂ : SSet.Edge v v'}
    {f₀₂ : SSet.Edge u v'} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (s : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂) (x : (P.obj a).total) :
    cellApp (D.natPair e₀₂ f₀₂) x ≫
        (Hom.functor ((D.cone v').leg c)).map (cellApp (P.cell t) x) =
      cellApp (V.cell s) ((Hom.functor ((D.cone u).leg a)).obj x) ≫
        (Hom.functor (V.map f₁₂)).map (cellApp (D.natPair e₀₁ f₀₁) x) ≫
          cellApp (D.natPair e₁₂ f₁₂) ((Hom.functor (P.map e₀₁)).obj x) := by
  simp only [natPair, cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight]
  exact transf_family_aux (V.cell s).1.hom (D.nu f₀₂ c).1.hom (cellApp (P.cell t) x)
    (cellApp ((D.cone u).cell e₀₂) x) (cellApp ((D.cone u).cell e₀₁) x)
    (cellApp ((D.cone u).cell e₁₂) ((Hom.functor (P.map e₀₁)).obj x))
    ((D.cone u).cell_comp t x) (cellApp (D.nu f₀₁ b) ((Hom.functor (P.map e₀₁)).obj x))
    (cellApp ((D.cone v).cell e₁₂) ((Hom.functor (P.map e₀₁)).obj x))
    (cellApp (D.nu f₀₁ c) _) (D.comm _ _ _) (cellApp (D.nu f₁₂ c) _)
    (D.cellApp_comp_nu s c _)

/-- The data between the two pullbacks. -/
def transf : Transf ![P.comap (fst K W), V.comap (snd K W)] where
  app w := (D.cone w.2).leg w.1
  nat e := D.natPair (e.map (fst K W)) (e.map (snd K W))
  comp t x := D.natPair_comp (t.map (fst K W)) (t.map (snd K W)) x

theorem transf_comap (g : W' ⟶ W) : D.transf.comap (K ◁ g) ≍ (D.comap g).transf := by
  have h : (fun ε => (![P.comap (fst K W), V.comap (snd K W)] ε).comap (K ◁ g)) =
      ![P.comap (fst K W'), (V.comap g).comap (snd K W')] :=
    funext fun ε => by rcases fin_two_cases ε with rfl | rfl <;> rfl
  exact Transf.heq_of_app h (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end CoconeFamily

namespace Transf

variable {P : CellMap k K} {V : CellMap k W} (τ : Transf ![P.comap (fst K W), V.comap (snd K W)])

/-- The morphism at a pair of vertices. -/
def legAt (v : W _⦋0⦌) (a : K _⦋0⦌) : P.obj a ⟶ V.obj v :=
  τ.app ((a, v) : (K ⊗ W) _⦋0⦌)

/-- The isomorphism at a pair of edges. -/
def natProd {a b : K _⦋0⦌} {v v' : W _⦋0⦌} (e : SSet.Edge a b) (f : SSet.Edge v v') :
    τ.legAt v a ≫ V.map f ⟶ P.map e ≫ τ.legAt v' b :=
  τ.nat (prodEdge e f)

theorem natProd_comp {a b c : K _⦋0⦌} {u v v' : W _⦋0⦌} {e₀₁ : SSet.Edge a b}
    {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c} {f₀₁ : SSet.Edge u v} {f₁₂ : SSet.Edge v v'}
    {f₀₂ : SSet.Edge u v'} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (s : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂) (x : (P.obj a).total) :
    cellApp (τ.natProd e₀₂ f₀₂) x ≫ (Hom.functor (τ.legAt v' c)).map (cellApp (P.cell t) x) =
      cellApp (V.cell s) ((Hom.functor (τ.legAt u a)).obj x) ≫
        (Hom.functor (V.map f₁₂)).map (cellApp (τ.natProd e₀₁ f₀₁) x) ≫
          cellApp (τ.natProd e₁₂ f₁₂) ((Hom.functor (P.map e₀₁)).obj x) :=
  τ.comp (prodTri t s) x

theorem legAt_id_eq (v : W _⦋0⦌) (a : K _⦋0⦌) :
    τ.legAt v a = τ.legAt v a ≫ V.map (SSet.Edge.id v) := by
  rw [V.map_id]
  exact (Category.comp_id _).symm

theorem id_legAt_eq (v : W _⦋0⦌) (a : K _⦋0⦌) :
    P.map (SSet.Edge.id a) ≫ τ.legAt v a = τ.legAt v a := by
  rw [P.map_id]
  exact Category.id_comp _

/-- The cocone over a vertex. -/
def slice (hτ : ∀ w, IsUnaryHom (τ.app w)) (v : W _⦋0⦌) : EdgeCocone P (V.obj v) where
  leg a := τ.legAt v a
  isUnary_leg a := hτ ((a, v) : (K ⊗ W) _⦋0⦌)
  cell {a _} e := eqToHom (τ.legAt_id_eq v a) ≫ τ.natProd e (SSet.Edge.id v)
  cell_comp t x := slice_comp_aux (P.cell t) (V.map_id v) ⟨_, V.cell_idComp _⟩
    _ _ _ x (τ.natProd_comp t (SSet.Edge.CompStruct.idComp (SSet.Edge.id v)) x) _ _

/-- The isomorphism over an edge. -/
def natAt {v v' : W _⦋0⦌} (f : SSet.Edge v v') (a : K _⦋0⦌) :
    τ.legAt v a ≫ V.map f ⟶ τ.legAt v' a :=
  τ.natProd (SSet.Edge.id a) f ≫ eqToHom (τ.id_legAt_eq v' a)

variable (hτ : ∀ w, IsUnaryHom (τ.app w))

theorem natProd_eq {a b : K _⦋0⦌} {v v' : W _⦋0⦌} (e : SSet.Edge a b) (f : SSet.Edge v v') :
    τ.natProd e f = PrOp.Fam.whiskerRight ((τ.slice hτ v).cell e) (V.map f) ≫
      PrOp.Fam.whiskerLeft (P.map e) (τ.natAt f b) :=
  nat_eq_aux (P.map_id b) (V.map_id v) ⟨_, P.cell_compId e⟩ ⟨_, V.cell_idComp f⟩ _ _ _
    (fun x => τ.natProd_comp (SSet.Edge.CompStruct.compId e)
      (SSet.Edge.CompStruct.idComp f) x) _ _

theorem natProd_eq' {a b : K _⦋0⦌} {v v' : W _⦋0⦌} (e : SSet.Edge a b) (f : SSet.Edge v v') :
    τ.natProd e f = τ.natAt f a ≫ (τ.slice hτ v').cell e :=
  nat_eq_aux' (P.map_id a) (V.map_id v') ⟨_, P.cell_idComp e⟩ ⟨_, V.cell_compId f⟩ _ _ _
    (fun x => τ.natProd_comp (SSet.Edge.CompStruct.idComp e)
      (SSet.Edge.CompStruct.compId f) x) _ _

/-- The family of cocones of data between the two pullbacks. -/
def family : CoconeFamily P V where
  cone := τ.slice hτ
  nu f a := τ.natAt f a
  comm f _ _ e x := comm_aux ((τ.natProd_eq' hτ e f).symm.trans (τ.natProd_eq hτ e f)) x
  comp_nu s a := comp_nu_aux (P.map_id a) ⟨_, P.cell_idComp _⟩ (V.cell s) _ _ _
    (τ.natProd_comp (SSet.Edge.CompStruct.idComp (SSet.Edge.id a)) s) _ _

theorem transf_family : (τ.family hτ).transf = τ :=
  eq_of_heq (Transf.heq_of_app rfl (fun _ => HEq.rfl) fun e =>
    heq_of_eq (τ.natProd_eq hτ (e.map (fst K W)) (e.map (snd K W))).symm)

end Transf

end FactorizationHomology.Bridge

end
