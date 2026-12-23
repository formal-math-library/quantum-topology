/-
The values of formal composites in an algebra of the symmetric monoidal bicategory monad.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Full

/-!
# Formal composites in an algebra

An algebra of the monad of free symmetric monoidal bicategories is a 2-globular set with a value
for each formal composite of its cells.

* `ComplementaryLemmas.StrictSymBicat.act₀`, `act₁`, `act₂`: the values of formal composites.
* `ComplementaryLemmas.StrictSymBicat.ops₁`: the operations on objects and 1-cells of an algebra.
* `ComplementaryLemmas.StrictSymBicat.act₁_eq`: a value can be computed one operation at a time.
-/

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

/-- The given operations on objects and 1-cells, with exactly one 2-cell between parallel
1-cells. -/
def SymOps₁.codiscrete (O : SymOps₁) : SymOps where
  toSymOps₁ := O
  Hom₂ _ _ := Unit
  id₂ _ := ()
  vcomp _ _ := ()
  whiskerLeft _ _ _ _ := ()
  whiskerRight _ _ := ()
  tensor₂ _ _ := ()
  cell _ := ()
  cellInv _ := ()

namespace StrictSymBicat

open CellTypes

variable (A : adjunction.toMonad.Algebra)

/-- The cells of an algebra, as generating cells. -/
abbrev gens : CellTypes := ofGlobular A.A

/-- The structure map of an algebra, on the cells of the free symmetric monoidal bicategory. -/
noncomputable def action : toGlobularSet (gens A).free.carrier ⟶ A.A := A.a

/-- The value of a formal tensor product of objects. -/
noncomputable def act₀ (w : (gens A).Word) : A.A.obj globe₀ := (action A).app globe₀ w

/-- The value of a formal composite of 1-cells. -/
noncomputable def act₁ {a b : (gens A).free.carrier} (p : a ⟶ b) : A.A.obj globe₁ :=
  (action A).app globe₁ (cell₁ p)

/-- The value of a class of formal composites of 2-cells. -/
noncomputable def act₂ {a b : (gens A).free.carrier} {p q : a ⟶ b} (x : p ⟶ q) :
    A.A.obj globe₂ :=
  (action A).app globe₂ (cell₂ x)

theorem map_act₁ {a b : (gens A).free.carrier} (p : a ⟶ b) :
    A.A.map (face₁₀ false) (act₁ A p) = act₀ A a ∧ A.A.map (face₁₀ true) (act₁ A p) = act₀ A b :=
  ⟨(NatTrans.naturality_apply (action A) (face₁₀ false) (cell₁ p)).symm,
    (NatTrans.naturality_apply (action A) (face₁₀ true) (cell₁ p)).symm⟩

theorem map_act₂ {a b : (gens A).free.carrier} {p q : a ⟶ b} (x : p ⟶ q) :
    A.A.map (face₂₁ false) (act₂ A x) = act₁ A p ∧ A.A.map (face₂₁ true) (act₂ A x) = act₁ A q :=
  ⟨(NatTrans.naturality_apply (action A) (face₂₁ false) (cell₂ x)).symm,
    (NatTrans.naturality_apply (action A) (face₂₁ true) (cell₂ x)).symm⟩

/-- The value of a formal composite of 1-cells, with its boundary. -/
noncomputable def actHom {a b : (gens A).free.carrier} (p : a ⟶ b) :
    (gens A).Hom (act₀ A a) (act₀ A b) :=
  ⟨act₁ A p, map_act₁ A p⟩

/-- The value of a class of formal composites of 2-cells, with its boundary. -/
noncomputable def actHom₂ {a b : (gens A).free.carrier} {p q : a ⟶ b} (x : p ⟶ q) :
    (gens A).Hom₂ (actHom A p) (actHom A q) :=
  ⟨act₂ A x, map_act₂ A x⟩

/-- The values of formal composites, as generating cells. -/
noncomputable def relabel : (cells (gens A).free).Map (.ofBicat (gens A).free) where
  obj w := Word.of ((action A).app globe₀ w)
  map p := Path₁.of ⟨(action A).app globe₁ p.1,
    (NatTrans.naturality_apply (action A) (face₁₀ false) p.1).symm.trans
      (congrArg ((action A).app globe₀) p.2.1),
    (NatTrans.naturality_apply (action A) (face₁₀ true) p.1).symm.trans
      (congrArg ((action A).app globe₀) p.2.2)⟩
  map₂ x := Quot.mk _ (Path₂.of ⟨(action A).app globe₂ x.1,
    (NatTrans.naturality_apply (action A) (face₂₁ false) x.1).symm.trans
      (congrArg ((action A).app globe₁) x.2.1),
    (NatTrans.naturality_apply (action A) (face₂₁ true) x.1).symm.trans
      (congrArg ((action A).app globe₁) x.2.2)⟩)

section Laws

theorem app_action {k : (GlobeCategory 2)ᵒᵖ} (x : A.A.obj k) :
    (action A).app k ((generating A.A).toGlobularMap.app k x) = x := by
  have h : (generating A.A).toGlobularMap ≫ action A = 𝟙 A.A := A.unit
  exact congrArg (fun m : A.A ⟶ A.A => m.app k x) h

theorem act₀_of (a : A.A.obj globe₀) : act₀ A (.of a) = a :=
  app_action A (k := globe₀) a

theorem act₁_of {a b : A.A.obj globe₀} (f : (gens A).Hom a b) : act₁ A (free₁ (.of f)) = f.1 :=
  (congrArg ((action A).app globe₁) ((generating A.A).cell₁_edge f).symm).trans
    (app_action A (k := globe₁) f.1)

theorem act₂_of {a b : A.A.obj globe₀} {f g : (gens A).Hom a b} (η : (gens A).Hom₂ f g) :
    act₂ A (free₂ (.of η)) = η.1 :=
  (congrArg ((action A).app globe₂) ((generating A.A).cell₂_disc η).symm).trans
    (app_action A (k := globe₂) η.1)

/-- The values of formal composites are determined by those of the generating cells. -/
theorem isExtension_toStrict {Q : GlobularSet 2} {N : SymmetricMonoidalBicat.{0, 0, 0}}
    (φ : (ofGlobular Q).Map (.ofBicat N)) :
    (Map.ofGlobularMap φ.toGlobularMap).IsExtension φ.toStrict where
  keepsOperations := φ.keepsOperations_toStrict
  obj _ := rfl
  map f := (φ.cell₁_edge f).symm.trans (Map.cell₁_ofGlobularMap φ.toGlobularMap f).symm
  map₂ η := (φ.cell₂_disc η).symm.trans (Map.cell₂_ofGlobularMap φ.toGlobularMap η).symm

theorem toGlobularMap_relabel :
    (relabel A).toGlobularMap = action A ≫ (generating A.A).toGlobularMap := by
  ext ⟨⟨k, hk⟩⟩ x
  match k with
  | 0 => rfl
  | 1 => exact ((generating A.A).cell₁_edge _).symm
  | 2 => exact ((generating A.A).cell₂_disc _).symm

theorem app_action_own {k : (GlobeCategory 2)ᵒᵖ}
    (x : (toGlobularSet (cells (gens A).free).free.carrier).obj k) :
    (action A).app k ((toGlobularSetMap (own (gens A).free).toStrict.toPseudofunctor).app k x) =
      (action A).app k ((toGlobularSetMap (Map.ofGlobularMap
        (relabel A).toGlobularMap).toStrict.toPseudofunctor).app k x) := by
  rw [toGlobularMap_relabel]
  have h : toGlobularSetMap (own (gens A).free).toStrict.toPseudofunctor ≫ action A =
      toGlobularSetMap (Map.ofGlobularMap
        (action A ≫ (generating A.A).toGlobularMap)).toStrict.toPseudofunctor ≫ action A := A.assoc
  exact congrArg (fun m : _ ⟶ A.A => m.app k x) h

theorem act₀_own (w : (cells (gens A).free).Word) :
    act₀ A ((own (gens A).free).val₀ w) = act₀ A ((relabel A).val₀ w) :=
  (app_action_own A (k := globe₀) w).trans
    (congrArg ((action A).app globe₀) ((isExtension_toStrict (relabel A)).obj_eq w).symm)

theorem act₁_own {v w : (cells (gens A).free).Word} (p : (cells (gens A).free).Path₁ v w) :
    act₁ A ((own (gens A).free).val₁ p) = act₁ A ((relabel A).val₁ p) :=
  (app_action_own A (k := globe₁) (cell₁ (free₁ p))).trans
    (congrArg ((action A).app globe₁) ((isExtension_toStrict (relabel A)).map_eq p).symm)

theorem act₂_own {v w : (cells (gens A).free).Word} {p q : (cells (gens A).free).Path₁ v w}
    (x : (cells (gens A).free).Path₂ p q) :
    act₂ A ((own (gens A).free).val₂ x) = act₂ A ((relabel A).val₂ x) :=
  (app_action_own A (k := globe₂) (cell₂ (free₂ x))).trans
    (congrArg ((action A).app globe₂) ((isExtension_toStrict (relabel A)).map₂_eq (free₂ x)).symm)

end Laws

/-- The value of a formal tensor product of objects, computed one operation at a time. -/
noncomputable def value₀ (w : (gens A).Word) : A.A.obj globe₀ :=
  Word.rec (motive := fun _ => A.A.obj globe₀) (fun a => a) (act₀ A .unit)
    (fun _ _ x y => act₀ A (.tensor (.of x) (.of y))) w

theorem act₀_eq (w : (gens A).Word) : act₀ A w = value₀ A w := by
  induction w with
  | of a => exact act₀_of A a
  | unit => rfl
  | tensor v w hv hw =>
    exact (act₀_own A (.tensor (.of v) (.of w))).trans
      (congrArg₂ (fun x y => act₀ A (.tensor (.of x) (.of y))) hv hw)

/-- The value of a formal composite of 1-cells, between given objects. -/
noncomputable def mk₁ {v w : (gens A).Word} (p : (gens A).Path₁ v w) :
    (gens A).Hom (value₀ A v) (value₀ A w) :=
  ⟨act₁ A p, (map_act₁ A p).1.trans (act₀_eq A v), (map_act₁ A p).2.trans (act₀_eq A w)⟩

/-- The operations on objects and 1-cells that an algebra carries. -/
noncomputable def ops₁ : SymOps₁ where
  Obj := A.A.obj globe₀
  Hom := (gens A).Hom
  unit := act₀ A .unit
  tensorObj a b := act₀ A (.tensor (.of a) (.of b))
  id a := (mk₁ A (.id (.of a)) :)
  comp f g := (mk₁ A (.comp (.of f) (.of g)) :)
  tensorHom f g := (mk₁ A (.tensor (.of f) (.of g)) :)
  assoc a b c := (mk₁ A (.assoc (.of a) (.of b) (.of c)) :)
  assocInv a b c := (mk₁ A (.assocInv (.of a) (.of b) (.of c)) :)
  left a := (mk₁ A (.left (.of a)) :)
  leftInv a := (mk₁ A (.leftInv (.of a)) :)
  right a := (mk₁ A (.right (.of a)) :)
  rightInv a := (mk₁ A (.rightInv (.of a)) :)
  braid a b := (mk₁ A (.braid (.of a) (.of b)) :)
  braidInv a b := (mk₁ A (.braidInv (.of a) (.of b)) :)

/-- The objects and 1-cells of an algebra as their own values. -/
noncomputable def self₁ : (gens A).Map (ops₁ A).codiscrete :=
  ⟨fun a => a, fun f => f, fun _ => ()⟩

/-- The value of a formal composite of 1-cells, computed one operation at a time. -/
noncomputable def value₁ {v w : (gens A).Word} (p : (gens A).Path₁ v w) :
    (gens A).Hom (value₀ A v) (value₀ A w) :=
  (self₁ A).eval₁ p

/-- A cell of dimension 1 determines its boundary. -/
theorem hom_ext {Q : GlobularSet 2} {a b a' b' : Q.obj globe₀} {f : (ofGlobular Q).Hom a b}
    {f' : (ofGlobular Q).Hom a' b'} (hf : f.1 = f'.1) :
    (⟨a, b, f⟩ : Σ a b, (ofGlobular Q).Hom a b) = ⟨a', b', f'⟩ := by
  obtain ⟨_, rfl, rfl⟩ := f
  obtain ⟨_, rfl, rfl⟩ := f'
  dsimp only at hf
  subst hf
  rfl

theorem comp_congr {a b c a' b' c' : A.A.obj globe₀} {f : (gens A).Hom a b} {g : (gens A).Hom b c}
    {f' : (gens A).Hom a' b'} {g' : (gens A).Hom b' c'} (hf : f.1 = f'.1) (hg : g.1 = g'.1) :
    act₁ A (free₁ (.comp (.of f) (.of g))) = act₁ A (free₁ (.comp (.of f') (.of g'))) := by
  cases hom_ext hf
  cases hom_ext hg
  rfl

theorem tensor_congr {a b c d a' b' c' d' : A.A.obj globe₀} {f : (gens A).Hom a b}
    {g : (gens A).Hom c d} {f' : (gens A).Hom a' b'} {g' : (gens A).Hom c' d'} (hf : f.1 = f'.1)
    (hg : g.1 = g'.1) :
    act₁ A (free₁ (.tensor (.of f) (.of g))) = act₁ A (free₁ (.tensor (.of f') (.of g'))) := by
  cases hom_ext hf
  cases hom_ext hg
  rfl

/-- The value of a formal composite of 1-cells can be computed one operation at a time. -/
theorem act₁_eq {v w : (gens A).Word} (p : (gens A).Path₁ v w) :
    act₁ A (free₁ p) = (value₁ A p).1 := by
  have r {v w : (gens A).Word → (gens A).Word} (k : ∀ a, (gens A).Path₁ (v a) (w a))
      (a : (gens A).Word) :
      act₁ A (free₁ (k (.of (act₀ A a)))) = act₁ A (free₁ (k (.of (value₀ A a)))) :=
    congrArg (fun x => act₁ A (free₁ (k (.of x)))) (act₀_eq A a)
  let u (a : (gens A).Word) : (cells (gens A).free).Word := .of a
  induction p with
  | of f => exact act₁_of A f
  | id a => exact (act₁_own A (.id (u a))).trans (r .id a)
  | comp f g hf hg =>
    exact (act₁_own A (.comp (gen₁ (free₁ f)) (gen₁ (free₁ g)))).trans
      (comp_congr A (f := actHom A f) (g := actHom A g) (f' := value₁ A f) (g' := value₁ A g) hf hg)
  | tensor f g hf hg =>
    exact (act₁_own A (.tensor (gen₁ (free₁ f)) (gen₁ (free₁ g)))).trans
      (tensor_congr A (f := actHom A f) (g := actHom A g) (f' := value₁ A f) (g' := value₁ A g)
        hf hg)
  | assoc a b c =>
    exact (act₁_own A (.assoc (u a) (u b) (u c))).trans ((r (fun x => .assoc x _ _) a).trans
      ((r (fun x => .assoc _ x _) b).trans (r (fun x => .assoc _ _ x) c)))
  | assocInv a b c =>
    exact (act₁_own A (.assocInv (u a) (u b) (u c))).trans
      ((r (fun x => .assocInv x _ _) a).trans ((r (fun x => .assocInv _ x _) b).trans
        (r (fun x => .assocInv _ _ x) c)))
  | left a => exact (act₁_own A (.left (u a))).trans (r .left a)
  | leftInv a => exact (act₁_own A (.leftInv (u a))).trans (r .leftInv a)
  | right a => exact (act₁_own A (.right (u a))).trans (r .right a)
  | rightInv a => exact (act₁_own A (.rightInv (u a))).trans (r .rightInv a)
  | braid a b =>
    exact (act₁_own A (.braid (u a) (u b))).trans ((r (fun x => .braid x _) a).trans
      (r (fun x => .braid _ x) b))
  | braidInv a b =>
    exact (act₁_own A (.braidInv (u a) (u b))).trans ((r (fun x => .braidInv x _) a).trans
      (r (fun x => .braidInv _ x) b))

end StrictSymBicat

end ComplementaryLemmas
