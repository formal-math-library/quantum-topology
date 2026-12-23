/-
The 2-groupoid of braided fusion categories with Müger centre sVect, as a superspace.
-/
import Canon.CategoryTheory.Monoidal.Fusion.BraidedEquivalenceBicategory
import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate

/-!
# The superspace `BMF1C^ndeg(sVect)`

Braided fusion categories with an identification of their Müger centre with `sVect`, compatible
braided equivalences and compatible natural isomorphisms form a 2-groupoid over the 2-groupoid
`EqBr` of braided fusion categories.  Its nerve is a superspace: the parity of `sVect` acts by
precomposing the identifications.

## Main definitions

* `HigherFusion.NondegenerateSimplex k ι`: the simplices of the nerve with vertices `ι`.
* `HigherFusion.nondegenerateSpace k`: the superspace `BMF1C^ndeg(sVect)`.
* `HigherFusion.ofStrings k`: the map to it from the nerve of the category of compatible braided
  equivalences.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Bicategory BraidedEquivalenceGroupoid

noncomputable section

namespace HigherFusion

open TensorCat

variable (k : Type u) [Field k]

open scoped Classical in
/-- The power of the parity automorphism of `sVect` by an element of `ℤ/2`. -/
def parityPow (z : Parity.{u + 1}) : 𝟭 (SuperVec k).1 ≅ 𝟭 (SuperVec k).1 :=
  if z = 1 then Iso.refl _ else (parity k).natIso

instance parityPow_isMonoidal (z : Parity.{u + 1}) : NatTrans.IsMonoidal (parityPow k z).hom := by
  unfold parityPow
  split
  · exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 (SuperVec k).1)))
  · infer_instance

theorem parityPow_one : parityPow k 1 = Iso.refl _ := if_pos rfl

theorem parityPow_mul (a b : Parity.{u + 1}) :
    parityPow k (a * b) = parityPow k a ≪≫ parityPow k b := by
  have h : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
    unfold Multiplicative; decide
  have hne : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{u + 1}) ≠ 1 := fun h' =>
    absurd (congrArg ULift.down h') (by decide)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
  · rw [show (ULift.up 1 : Parity.{u + 1}) = 1 from rfl]; simp [parityPow_one]
  · rw [show (ULift.up 1 : Parity.{u + 1}) = 1 from rfl]; simp [parityPow_one]
  · rw [show (ULift.up 1 : Parity.{u + 1}) = 1 from rfl]; simp [parityPow_one]
  · rw [show (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{u + 1}) *
        ULift.up (Multiplicative.ofAdd 1) = 1 from ULift.ext _ _ (by decide), parityPow_one]
    unfold parityPow
    rw [if_neg hne]
    exact Iso.ext (NatTrans.ext (funext fun X => ((parity k).toIdInvolution.square X).symm))

variable {k}

namespace SVectNondegenerate

/-- The underlying braided fusion category, as an object of `EqBr`. -/
abbrev toBraidedFusionCat (A : SVectNondegenerate k) : BraidedFusionCat.{u, u, u} k where
  carrier := A.carrier

/-- The functor of a 1-morphism of `EqBr`. -/
abbrev functorOf {A B : SVectNondegenerate k} (f : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat) :
    A.carrier ⥤ B.carrier :=
  f.of.obj.toFunctor

instance laxMonoidalFunctorOf {A B : SVectNondegenerate k}
    (f : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat) : (functorOf f).LaxMonoidal :=
  f.of.obj.laxMonoidal

/-- An identification of a Müger centre with `sVect`, precomposed with a power of the parity. -/
def parityIso (z : Parity.{u + 1}) (A : SVectNondegenerate k) : A.embedding ≅ A.embedding :=
  (Functor.leftUnitor A.embedding).symm ≪≫ Functor.isoWhiskerRight (parityPow k z) A.embedding ≪≫
    Functor.leftUnitor A.embedding

theorem parityIso_app (z : Parity.{u + 1}) (A : SVectNondegenerate k) (e : (SuperVec k).1) :
    (parityIso z A).hom.app e = A.embedding.map ((parityPow k z).hom.app e) :=
  (Category.id_comp _).trans (Category.comp_id _)

end SVectNondegenerate

open SVectNondegenerate

variable (k) in
/-- A simplex with vertices `ι` of the nerve of the 2-groupoid of braided fusion categories with
Müger centre identified with `sVect`: such a category at each vertex, a compatible braided
equivalence on each edge, and a compatible monoidal natural isomorphism between the composite of
two edges and the third edge on each triangle, associative on each tetrahedron.

See more: dhjnppry-classification-fusion-2 p.9
Convention: simplices are pseudofunctors, not required to be strictly unital: the edge from a vertex to itself, being an equivalence isomorphic to its square, is the identity up to a unique isomorphism that respects this one. -/
structure NondegenerateSimplex (ι : Type) [Preorder ι] where
  /-- The braided fusion categories, with their identifications. -/
  obj : ι → SVectNondegenerate k
  /-- The braided equivalences. -/
  hom {i j : ι} (p : i ≤ j) : (obj i).toBraidedFusionCat ⟶ (obj j).toBraidedFusionCat
  /-- The equivalences are compatible with the identifications. -/
  iso {i j : ι} (p : i ≤ j) : (obj i).embedding ⋙ functorOf (hom p) ≅ (obj j).embedding
  /-- The compatibilities are monoidal. -/
  iso_isMonoidal {i j : ι} (p : i ≤ j) : NatTrans.IsMonoidal (iso p).hom
  /-- The monoidal natural isomorphisms. -/
  comp {i j l : ι} (p : i ≤ j) (q : j ≤ l) : hom p ≫ hom q ⟶ hom (p.trans q)
  /-- They are compatible with the identifications. -/
  comp_iso {i j l : ι} (p : i ≤ j) (q : j ≤ l) (e : (SuperVec k).1) :
    (natTrans (comp p q)).app ((obj i).embedding.obj e) ≫ (iso (p.trans q)).hom.app e =
      (functorOf (hom q)).map ((iso p).hom.app e) ≫ (iso q).hom.app e
  /-- They are associative. -/
  comp_assoc {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    comp p q ▷ hom r ≫ comp (p.trans q) r =
      (α_ (hom p) (hom q) (hom r)).hom ≫ hom p ◁ comp q r ≫ comp p (q.trans r)

namespace NondegenerateSimplex

variable {ι κ : Type} [Preorder ι] [Preorder κ]

theorem ext' {x y : NondegenerateSimplex k ι} (h : x.obj = y.obj)
    (h₁ : ∀ {i j : ι} (p : i ≤ j), HEq (x.hom p) (y.hom p))
    (h₂ : ∀ {i j : ι} (p : i ≤ j), HEq (x.iso p) (y.iso p))
    (h₃ : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), HEq (x.comp p q) (y.comp p q)) : x = y := by
  obtain ⟨X, F, a, _, c, _, _⟩ := x
  obtain ⟨Y, G, b, _, d, _, _⟩ := y
  dsimp only at h h₁ h₂ h₃
  subst h
  obtain rfl : @F = @G := funext fun _ => funext fun _ => funext fun p => eq_of_heq (h₁ p)
  obtain rfl : @a = @b := funext fun _ => funext fun _ => funext fun p => eq_of_heq (h₂ p)
  obtain rfl : @c = @d := funext fun _ => funext fun _ => funext fun _ =>
    funext fun p => funext fun q => eq_of_heq (h₃ p q)
  rfl

/-- A simplex pulled back along a monotone map of vertices. -/
def pullback (x : NondegenerateSimplex k κ) (f : ι →o κ) : NondegenerateSimplex k ι where
  obj i := x.obj (f i)
  hom p := x.hom (f.monotone p)
  iso p := x.iso (f.monotone p)
  iso_isMonoidal p := x.iso_isMonoidal (f.monotone p)
  comp p q := x.comp (f.monotone p) (f.monotone q)
  comp_iso p q := x.comp_iso (f.monotone p) (f.monotone q)
  comp_assoc p q r := x.comp_assoc (f.monotone p) (f.monotone q) (f.monotone r)

section Action

variable {n : ℕ} (z : ComposableArrows ParityCat.{u + 1} n)
  (x : NondegenerateSimplex k (Fin (n + 1)))

/-- The compatibility on an edge, multiplied by the power of the parity on it. -/
def smulIso {i j : Fin (n + 1)} (p : i ≤ j) :
    (x.obj i).embedding ⋙ functorOf (x.hom p) ≅ (x.obj j).embedding :=
  x.iso p ≪≫ parityIso (z.map (homOfLE p)) (x.obj j)

theorem smulIso_app {i j : Fin (n + 1)} (p : i ≤ j) (e : (SuperVec k).1) :
    (smulIso z x p).hom.app e = (x.iso p).hom.app e ≫
      (x.obj j).embedding.map ((parityPow k (z.map (homOfLE p))).hom.app e) :=
  congrArg ((x.iso p).hom.app e ≫ ·) (parityIso_app _ _ e)

theorem smulIso_isMonoidal {i j : Fin (n + 1)} (p : i ≤ j) :
    NatTrans.IsMonoidal (smulIso z x p).hom := by
  have := x.iso_isMonoidal p
  dsimp only [smulIso, parityIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
  infer_instance

theorem comp_smulIso {i j l : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l) (e : (SuperVec k).1) :
    (natTrans (x.comp p q)).app ((x.obj i).embedding.obj e) ≫
        (smulIso z x (p.trans q)).hom.app e =
      (functorOf (x.hom q)).map ((smulIso z x p).hom.app e) ≫ (smulIso z x q).hom.app e := by
  have hz : parityPow k (z.map (homOfLE (p.trans q))) =
      parityPow k (z.map (homOfLE p)) ≪≫ parityPow k (z.map (homOfLE q)) := by
    rw [show z.map (homOfLE (p.trans q)) =
        (@id Parity.{u + 1} (z.map (homOfLE q)) * @id Parity.{u + 1} (z.map (homOfLE p))) from
      (congrArg z.map (Subsingleton.elim _ _)).trans (z.map_comp (homOfLE p) (homOfLE q)),
      mul_comm, parityPow_mul]
    rfl
  have hn := (x.iso q).hom.naturality ((parityPow k (z.map (homOfLE p))).hom.app e)
  simp only [Functor.comp_map] at hn
  simp only [smulIso_app, hz, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    reassoc_of% hn]
  rw [← Category.assoc, x.comp_iso p q e]
  exact Category.assoc _ _ _

/-- The action of a simplex of `Bℤ/2`: the compatibility on each edge is multiplied by the power
of the parity on it. -/
def smul : NondegenerateSimplex k (Fin (n + 1)) where
  obj := x.obj
  hom := x.hom
  iso := smulIso z x
  iso_isMonoidal := smulIso_isMonoidal z x
  comp := x.comp
  comp_iso := comp_smulIso z x
  comp_assoc := x.comp_assoc

end Action

theorem one_smul {n : ℕ} (x : NondegenerateSimplex k (Fin (n + 1))) :
    smul ((Functor.const _).obj (SingleObj.star Parity.{u + 1})) x = x :=
  ext' rfl (fun _ => HEq.rfl) (fun {i j} p => heq_of_eq <| by
    ext e
    refine (congrArg (_ ≫ ·) (parityIso_app _ _ e)).trans ?_
    rw [show ((Functor.const (Fin (n + 1))).obj (SingleObj.star Parity.{u + 1})).map (homOfLE p) =
      (1 : Parity.{u + 1}) from rfl, parityPow_one]
    exact (congrArg (_ ≫ ·) ((x.obj j).embedding.map_id e)).trans (Category.comp_id _))
    fun _ _ => HEq.rfl

theorem mul_smul {n : ℕ} (z w : ComposableArrows ParityCat.{u + 1} n)
    (x : NondegenerateSimplex k (Fin (n + 1))) :
    smul (Functor.prod' z w ⋙ ParityCat.mulFunctor) x = smul z (smul w x) :=
  ext' rfl (fun _ => HEq.rfl) (fun {i j} p => heq_of_eq <| by
    ext e
    refine (congrArg (_ ≫ ·) (parityIso_app _ _ e)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (congrArg ((x.iso p).hom.app e ≫ ·)
      (parityIso_app (w.map (homOfLE p)) (x.obj j) e))
      (parityIso_app (z.map (homOfLE p)) (x.obj j) e)).symm
    rw [show (Functor.prod' z w ⋙ ParityCat.mulFunctor).map (homOfLE p) =
      (@id Parity.{u + 1} (z.map (homOfLE p)) * @id Parity.{u + 1} (w.map (homOfLE p))) from rfl,
      mul_comm, parityPow_mul]
    exact (congrArg (_ ≫ ·) ((x.obj j).embedding.map_comp _ _)).trans (Category.assoc _ _ _).symm)
    fun _ _ => HEq.rfl

end NondegenerateSimplex

variable (k) in
/-- The superspace `BMF1C^ndeg(sVect)`: the 2-groupoid of braided fusion categories with an
identification of their Müger centre with `sVect`, compatible braided equivalences and compatible
natural isomorphisms, with `Aut^br(sVect)` acting by precomposing the identifications.

See more: dhjnppry-classification-fusion-2 p.9
Convention: a 2-groupoid is a space through its nerve, unnormalised; the field is any, the source's being ℂ, and in characteristic two the action is trivial. -/
def nondegenerateSpace : Superspace.{u + 1} where
  X :=
    { obj := fun n => NondegenerateSimplex k (Fin (n.unop.len + 1))
      map := fun f => ↾fun x => x.pullback f.unop.toOrderHom }
  mod :=
    { smul :=
        { app := fun _ => ↾fun x => NondegenerateSimplex.smul x.1 x.2
          naturality := fun _ _ _ => rfl }
      one_smul := by
        ext n x
        exact NondegenerateSimplex.one_smul x.2
      mul_smul := by
        ext n x
        exact NondegenerateSimplex.mul_smul x.1.1 x.1.2 x.2 }

namespace SVectNondegenerate

variable {A B C : SVectNondegenerate k}

/-- A compatible braided equivalence as a 1-morphism of `EqBr`. -/
def Hom.toEquivalence (f : A ⟶ B) : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat :=
  ⟨⟨LaxMonoidalFunctor.of (Hom.functor f),
    ⟨inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (Hom.functor f))),
      fun X Y => inferInstanceAs (IsIso (Functor.LaxMonoidal.μ (Hom.functor f) X Y))⟩,
    ⟨(Hom.equivalence f).1, (Hom.equivalence f).2.1⟩, (Hom.equivalence f).2.2,
    fun X Y => Functor.LaxBraided.braided (F := Hom.functor f) X Y⟩⟩

/-- Strictly composable equivalences compose in `EqBr`. -/
def Hom.toEquivalenceComp (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (w : h = f ≫ g) :
    toEquivalence f ≫ toEquivalence g ⟶ toEquivalence h :=
  eqToHom (congrArg toEquivalence w).symm

theorem Hom.toEquivalenceComp_heq (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (w : h = f ≫ g) :
    HEq (toEquivalenceComp f g h w) (𝟙 (toEquivalence f ≫ toEquivalence g)) :=
  eqToHom_heq_id_dom _ _ _

theorem natTrans_eqToHom {f g : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat} (h : f = g)
    (X : A.carrier) :
    (natTrans (eqToHom h)).app X = eqToHom (congrArg (fun f => (functorOf f).obj X) h) := by
  subst h
  rfl

theorem Hom.toEquivalenceComp_iso (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (w : h = f ≫ g)
    (e : (SuperVec k).1) :
    (natTrans (toEquivalenceComp f g h w)).app (A.embedding.obj e) ≫ (Hom.iso h).hom.app e =
      (Hom.functor g).map ((Hom.iso f).hom.app e) ≫ (Hom.iso g).hom.app e := by
  subst w
  exact (Category.id_comp _).trans (Hom.comp_iso f g e)

theorem Hom.toEquivalenceComp_assoc {D : SVectNondegenerate k} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (fg : A ⟶ C) (gh : B ⟶ D) (t : A ⟶ D) (h₁ : fg = f ≫ g) (h₂ : gh = g ≫ h) (h₃ : t = fg ≫ h)
    (h₄ : t = f ≫ gh) :
    toEquivalenceComp f g fg h₁ ▷ toEquivalence h ≫ toEquivalenceComp fg h t h₃ =
      (α_ (toEquivalence f) (toEquivalence g) (toEquivalence h)).hom ≫
        toEquivalence f ◁ toEquivalenceComp g h gh h₂ ≫ toEquivalenceComp f gh t h₄ := by
  subst h₁ h₂ h₃
  refine hom_ext fun X => ?_
  have h₅ : (natTrans (toEquivalenceComp f (g ≫ h) ((f ≫ g) ≫ h) h₄)).app X = 𝟙 _ :=
    natTrans_eqToHom (congrArg toEquivalence h₄).symm X
  change (Hom.functor h).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫
    (natTrans (toEquivalenceComp f (g ≫ h) ((f ≫ g) ≫ h) h₄)).app X
  rw [h₅, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).symm

/-- A power of the parity does not change the underlying equivalence. -/
theorem Hom.toEquivalence_comp_pow (f : A ⟶ B) (z : Parity.{u + 1}) :
    toEquivalence (f ≫ (parityAction (k := k)).pow z B) = toEquivalence f := by
  refine Eq.trans ?_ (congrArg toEquivalence (Category.comp_id f))
  unfold IdInvolution.pow
  split <;> rfl

theorem Hom.iso_comp_pow (f : A ⟶ B) (z : Parity.{u + 1}) :
    HEq (Hom.iso (f ≫ (parityAction (k := k)).pow z B)) (Hom.iso f ≪≫ parityIso z B) := by
  by_cases h : z = 1
  · subst h
    rw [IdInvolution.pow_one]
    refine (congr_arg_heq (fun g => Hom.iso g) (Category.comp_id f)).trans (heq_of_eq ?_)
    ext e
    refine Eq.trans ?_ (congrArg ((Hom.iso f).hom.app e ≫ ·) (parityIso_app 1 B e)).symm
    rw [parityPow_one]
    exact ((congrArg (_ ≫ ·) (B.embedding.map_id e)).trans (Category.comp_id _)).symm
  · rw [show (parityAction (k := k)).pow z B = twist B from if_neg h]
    refine heq_of_eq (Iso.ext (NatTrans.ext (funext fun e => ?_)))
    refine (Hom.comp_iso f (twist B) e).trans ?_
    refine Eq.trans ?_ (congrArg ((Hom.iso f).hom.app e ≫ ·) (parityIso_app z B e)).symm
    rw [twist_app, parityPow, if_neg h]
    rfl

end SVectNondegenerate

open SVectNondegenerate

/-- A string of compatible braided equivalences, composed strictly, as a simplex. -/
def NondegenerateSimplex.ofString {ι : Type} [Preorder ι] (x : ι ⥤ SVectNondegenerate k) :
    NondegenerateSimplex k ι where
  obj := x.obj
  hom p := Hom.toEquivalence (x.map (homOfLE p))
  iso p := Hom.iso (x.map (homOfLE p))
  iso_isMonoidal p := Hom.isMonoidal (x.map (homOfLE p))
  comp p q := Hom.toEquivalenceComp _ _ _ (x.map_comp (homOfLE p) (homOfLE q))
  comp_iso _ _ e := Hom.toEquivalenceComp_iso _ _ _ _ e
  comp_assoc _ _ _ := Hom.toEquivalenceComp_assoc _ _ _ _ _ _ _ _ _ _

theorem NondegenerateSimplex.ofString_smul {n : ℕ} (z : ComposableArrows ParityCat.{u + 1} n)
    (x : ComposableArrows (SVectNondegenerate k) n) :
    ofString (Functor.prod' z x ⋙ (parityAction (k := k)).actFunctor) = smul z (ofString x) := by
  have he : ∀ {i j : Fin (n + 1)} (p : i ≤ j),
      Hom.toEquivalence ((Functor.prod' z x ⋙ parityAction.actFunctor).map (homOfLE p)) =
        Hom.toEquivalence (x.map (homOfLE p)) :=
    fun p => Hom.toEquivalence_comp_pow _ _
  refine ext' rfl (fun p => heq_of_eq (he p)) (fun p => Hom.iso_comp_pow _ _) fun p q => ?_
  exact (Hom.toEquivalenceComp_heq _ _ _ (Functor.map_comp _ (homOfLE p) (homOfLE q))).trans
    ((congr_arg_heq (fun g => 𝟙 g) (congrArg₂ (· ≫ ·) (he p) (he q))).trans
      (Hom.toEquivalenceComp_heq _ _ _ (x.map_comp (homOfLE p) (homOfLE q))).symm)

variable (k) in
/-- The map to `BMF1C^ndeg(sVect)` from the nerve of the category of compatible braided
equivalences: a string of equivalences goes to the simplex of its strict composites. -/
def ofStrings : (parityAction (k := k)).superspace ⟶ nondegenerateSpace k where
  hom := { app := fun _ => ↾fun x => NondegenerateSimplex.ofString x
           naturality := fun _ _ _ => rfl }
  isModHom := ⟨by
    ext n x
    exact NondegenerateSimplex.ofString_smul x.1 x.2⟩

end HigherFusion

end
