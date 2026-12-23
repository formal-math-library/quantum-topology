/-
The monoidal product of loops at the unit of a symmetric monoidal higher category is their
composition, as an isomorphism of functors.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.RelativeComposite
import Canon.Lemmas.HigherCat.EndomorphismFold
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.LoopingCompletion

/-!
# The product of loops is their composite, naturally

The argument of Eckmann and Hilton for functors: let the objects of a category `E` be pairs of
objects of `C`, by functors `p` and `q`, and let `E` and `C` have operations with units that `p`,
`q` and a third functor `μ` keep. Then `μ` sends a pair to the product of its two parts, naturally.

This is applied to a symmetric monoidal Segal space `M` with values in higher categories and a
family `b` of objects of its values that the maps of `Γ` keep. The endomorphisms of `b` again form a
symmetric monoidal Segal space. If a functor `V` reads the endomorphisms over `⟨1⟩` in a category
`C`, so that composites go to the products of an operation `m` with unit, then `V` sends the
monoidal product of two endomorphisms to the product of their values, naturally. The iterated loops
of the values of `M` arise by taking endomorphisms of the identities again and again.

## Main statements

* `Checks.StateSpaceProduct.nonempty_iso_prod'_comp`: the argument of Eckmann and Hilton.
* `Checks.StateSpaceProduct.isSymmetricMonoidal_endGamma`: the endomorphisms of a family of objects
  are symmetric monoidal.
* `Checks.StateSpaceProduct.nonempty_fold_iso`: the value of a product is the product of the values.
* `Checks.StateSpaceProduct.iteratedEndGamma_succ`: the first step of iterated loops.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Checks.StateSpaceProduct

noncomputable section

section Interchange

variable {B C D E K : Type*} [Category* B] [Category* C] [Category* D] [Category* E] [Category* K]

/-- Two functors to `D` are isomorphic when their composites with `p` and with `q` are, for functors
`p` and `q` from `D` that are full and faithful together. -/
theorem nonempty_iso_of_prod' (p : D ⥤ C) (q : D ⥤ E) [(p.prod' q).Full] [(p.prod' q).Faithful]
    {F G : B ⥤ D} (h : Nonempty (F ⋙ p ≅ G ⋙ p)) (h' : Nonempty (F ⋙ q ≅ G ⋙ q)) :
    Nonempty (F ≅ G) := by
  obtain ⟨α⟩ := h
  obtain ⟨β⟩ := h'
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful (p.prod' q)).whiskeringRight B).preimageIso
    ((prodFunctorToFunctorProd B C E).mapIso (α.prod β))⟩

/-- Functors are isomorphic when their composites after an equivalence are. -/
theorem nonempty_iso_of_isEquivalence (T : B ⥤ C) [T.IsEquivalence] {F G : C ⥤ D}
    (h : Nonempty (T ⋙ F ≅ T ⋙ G)) : Nonempty (F ≅ G) :=
  h.map fun i => (T.asEquivalence.invFunIdAssoc F).symm ≪≫ Functor.isoWhiskerLeft _ i ≪≫
    T.asEquivalence.invFunIdAssoc G

/-- Let `N` be an equivalence that is `L` followed by `T` and `Q`, and let `V` invert `L` after `T`.
Then `V` is `Q` followed by the inverse of `N`. -/
theorem nonempty_iso_comp_inv {L : C ⥤ B} [L.IsEquivalence] {T : B ⥤ D} {V : D ⥤ C}
    [V.IsEquivalence] (h : Nonempty (T ⋙ V ≅ L.inv)) {Q : D ⥤ E} {N : C ⥤ E} [N.IsEquivalence]
    (h' : Nonempty (L ⋙ T ⋙ Q ≅ N)) : Nonempty (V ≅ Q ⋙ N.inv) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := h'
  have : (T ⋙ V).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  have : T.IsEquivalence := Functor.isEquivalence_of_comp_right T V
  exact nonempty_iso_of_isEquivalence (L ⋙ T) ⟨Functor.isoWhiskerLeft L i ≪≫
    L.asEquivalence.unitIso.symm ≪≫ N.asEquivalence.unitIso ≪≫
      (Functor.isoWhiskerRight j N.inv).symm⟩

/-- Isomorphic pairs of functors have isomorphic products for an operation `m`. -/
theorem nonempty_iso_prod'_comp_congr (m : C × C ⥤ D) {F F' G G' : B ⥤ C} (h : Nonempty (F ≅ F'))
    (h' : Nonempty (G ≅ G')) : Nonempty (F.prod' G ⋙ m ≅ F'.prod' G' ⋙ m) := by
  obtain ⟨α⟩ := h
  obtain ⟨β⟩ := h'
  exact ⟨Functor.isoWhiskerRight ((prodFunctorToFunctorProd B C C).mapIso (α.prod β)) m⟩

/-- Let three functors from a category `K` of witnesses, the first two faithful together, be given,
and for the objects of `B` witnesses whose images are those of three functors from `B`. If every
morphism of `B` has a morphism of witnesses over it, then a functor from `B` to `K` lies over the
three functors. -/
theorem exists_functor_of_witnesses {f : K ⥤ C} {s : K ⥤ D} {c : K ⥤ E} [(f.prod' s).Faithful]
    {F : B ⥤ C} {S : B ⥤ D} {G : B ⥤ E} {t : B → K} {i : ∀ p, f.obj (t p) ≅ F.obj p}
    {j : ∀ p, s.obj (t p) ≅ S.obj p} {l : ∀ p, c.obj (t p) ≅ G.obj p}
    (h : ∀ {p q : B} (r : p ⟶ q), ∃ u : t p ⟶ t q, f.map u ≫ (i q).hom = (i p).hom ≫ F.map r ∧
      s.map u ≫ (j q).hom = (j p).hom ≫ S.map r ∧ c.map u ≫ (l q).hom = (l p).hom ≫ G.map r) :
    ∃ T : B ⥤ K, Nonempty (T ⋙ f ≅ F) ∧ Nonempty (T ⋙ s ≅ S) ∧ Nonempty (T ⋙ c ≅ G) := by
  choose u h₁ h₂ h₃ using @h
  have ext : ∀ {p q : B} {v w : t p ⟶ t q}, f.map v ≫ (i q).hom = f.map w ≫ (i q).hom →
      s.map v ≫ (j q).hom = s.map w ≫ (j q).hom → v = w := fun e e' =>
    (f.prod' s).map_injective (Prod.ext ((cancel_mono _).1 e) ((cancel_mono _).1 e'))
  let T : B ⥤ K :=
    { obj := t
      map r := u r
      map_id p := ext (by simp [h₁]) (by simp [h₂])
      map_comp q r := ext (by simp [h₁, reassoc_of% h₁ q]) (by simp [h₂, reassoc_of% h₂ q]) }
  exact ⟨T, ⟨NatIso.ofComponents i h₁⟩, ⟨NatIso.ofComponents j h₂⟩, ⟨NatIso.ofComponents l h₃⟩⟩

/-- The argument of Eckmann and Hilton. Let `E` have an operation, with factors `f` and `s` and
product `c` on a category `K` of witnesses, and `C` an operation `m` with unit `I`. Let `p`, `q` and
`μ` be functors from `E` to `C` that keep the operations, `p` and `q` full and faithful together,
with functors `i` and `j` from `C` to `E` that put an object next to the unit. Then `μ` is the
product of `p` and `q`. -/
theorem nonempty_iso_prod'_comp {f s c : K ⥤ E} [(f.prod' s).IsEquivalence] {m : C × C ⥤ C} {I : C}
    (hr : Nonempty ((𝟭 C).prod' ((Functor.const C).obj I) ⋙ m ≅ 𝟭 C))
    (hl : Nonempty (((Functor.const C).obj I).prod' (𝟭 C) ⋙ m ≅ 𝟭 C))
    {p q μ : E ⥤ C} [(p.prod' q).Full] [(p.prod' q).Faithful]
    (hp : Nonempty (c ⋙ p ≅ (f ⋙ p).prod' (s ⋙ p) ⋙ m))
    (hq : Nonempty (c ⋙ q ≅ (f ⋙ q).prod' (s ⋙ q) ⋙ m))
    (hμ : Nonempty (c ⋙ μ ≅ (f ⋙ μ).prod' (s ⋙ μ) ⋙ m)) {i j : C ⥤ E}
    (hip : Nonempty (i ⋙ p ≅ 𝟭 C)) (hiq : Nonempty (i ⋙ q ≅ (Functor.const C).obj I))
    (hiμ : Nonempty (i ⋙ μ ≅ 𝟭 C)) (hjp : Nonempty (j ⋙ p ≅ (Functor.const C).obj I))
    (hjq : Nonempty (j ⋙ q ≅ 𝟭 C)) (hjμ : Nonempty (j ⋙ μ ≅ 𝟭 C)) :
    Nonempty (μ ≅ p.prod' q ⋙ m) := by
  let S : E ⥤ K := (p ⋙ i).prod' (q ⋙ j) ⋙ (f.prod' s).inv
  have e : S ⋙ f.prod' s ≅ (p ⋙ i).prod' (q ⋙ j) :=
    Functor.isoWhiskerLeft _ (f.prod' s).asEquivalence.counitIso
  have e₁ : S ⋙ f ≅ p ⋙ i := Functor.isoWhiskerRight e (CategoryTheory.Prod.fst E E)
  have e₂ : S ⋙ s ≅ q ⋙ j := Functor.isoWhiskerRight e (CategoryTheory.Prod.snd E E)
  have key : ∀ (r : E ⥤ C), Nonempty (c ⋙ r ≅ (f ⋙ r).prod' (s ⋙ r) ⋙ m) → ∀ {a b : C ⥤ C},
      Nonempty (i ⋙ r ≅ a) → Nonempty (j ⋙ r ≅ b) →
        Nonempty ((S ⋙ c) ⋙ r ≅ (p ⋙ a).prod' (q ⋙ b) ⋙ m) := fun r ⟨h⟩ a b ⟨ha⟩ ⟨hb⟩ => by
    obtain ⟨h'⟩ := nonempty_iso_prod'_comp_congr m
      ⟨Functor.isoWhiskerRight e₁ r ≪≫ Functor.isoWhiskerLeft p ha⟩
      ⟨Functor.isoWhiskerRight e₂ r ≪≫ Functor.isoWhiskerLeft q hb⟩
    exact ⟨Functor.isoWhiskerLeft S h ≪≫ h'⟩
  obtain ⟨t⟩ : Nonempty (S ⋙ c ≅ 𝟭 E) := by
    refine nonempty_iso_of_prod' p q ?_ ?_
    · obtain ⟨h⟩ := key p hp hip hjp
      exact ⟨h ≪≫ Functor.isoWhiskerLeft p hr.some⟩
    · obtain ⟨h⟩ := key q hq hiq hjq
      exact ⟨h ≪≫ Functor.isoWhiskerLeft q hl.some⟩
  obtain ⟨h⟩ := key μ hμ hiμ hjμ
  exact ⟨(Functor.isoWhiskerRight t μ).symm ≪≫ h⟩

end Interchange

section EndGamma

variable {n : ℕ} (M : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
  (b : ∀ m : SegalGamma, (M.obj m).Obj)
  (hb : ∀ {m m' : SegalGamma} (f : m ⟶ m'), objMap (M.map f) (b m) = b m')

/-- The endomorphisms of a family of objects that the maps of `Γ` keep. -/
def endGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj m := (M.obj m).homSpace (b m) (b m)
  map f := homSpaceMapOfEq (M.map f) (hb f) (hb f)
  map_id m := by
    have : ∀ (φ : M.obj m ⟶ M.obj m) (_ : φ = 𝟙 _) (h : objMap φ (b m) = b m),
        homSpaceMapOfEq φ h h = 𝟙 _ := by
      rintro _ rfl h
      exact homSpaceMapOfEq_id _ _ _ _
    exact this _ (M.map_id m) _
  map_comp {m m' m''} f g := by
    have : ∀ (φ : M.obj m ⟶ M.obj m'') (_ : φ = M.map f ≫ M.map g) (h : objMap φ (b m) = b m''),
        homSpaceMapOfEq φ h h =
          homSpaceMapOfEq (M.map f) (hb f) (hb f) ≫ homSpaceMapOfEq (M.map g) (hb g) (hb g) := by
      rintro _ rfl h
      exact homSpaceMapOfEq_comp _ _ _ _ _ _ _ _
    exact this _ (M.map_comp f g) _

variable {M}

/-- The endomorphisms of the objects form a symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_endGamma (hM : IsSymmetricMonoidal M) :
    IsSymmetricMonoidal (endGamma M b hb) :=
  have kM : ∀ (m : SegalGamma) K, SSet.KanComplex ((M.obj m).obj K) := fun m K =>
    (hM.1 m).1.kanComplex_obj (Fin.last _) K.unop
  ⟨fun m => (hM.1 m).homSpace _ _, fun m => isWeakEquivalence_pi_lift_homSpaceMapOfEq_app
    (fun β => M.map (SegalGamma.segalMorphism m β)) (fun _ => hb _) (fun _ => hb _) (kM m)
    (fun _ => kM _) (hM.2 m)⟩

end EndGamma

section Gamma

variable {E : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)} (hE : IsSymmetricMonoidal E)

include hE

/-- The images under the two Segal morphisms of `⟨2⟩` are full and faithful together. -/
theorem full_and_faithful_segalPair :
    ((hoCat.map (E.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)))).Full ∧
      ((hoCat.map (E.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)))).Faithful := by
  have := hE.isEquivalence_hoSegalFunctor 2
  refine ⟨⟨fun {p q} φ => ?_⟩, ⟨fun {p q} φ ψ h => ?_⟩⟩
  · refine ⟨(hoSegalFunctor E 2).preimage
      (Fin.cases φ.1 fun i => Fin.cases φ.2 (fun j => j.elim0) i), ?_⟩
    have h := (hoSegalFunctor E 2).map_preimage (X := p) (Y := q)
      (Fin.cases φ.1 fun i => Fin.cases φ.2 (fun j => j.elim0) i)
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  · exact (hoSegalFunctor E 2).map_injective
      (funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))

/-- All functors to the homotopy category of the value at `⟨0⟩` are isomorphic. -/
theorem nonempty_iso_zero {B : Type*} [Category* B] (F G : B ⥤ hoCat (E.obj (0 : ℕ))) :
    Nonempty (F ≅ G) := by
  have := hE.isEquivalence_hoSegalFunctor 0
  have h := Functor.FullyFaithful.ofFullyFaithful (hoSegalFunctor E 0)
  exact ⟨(h.whiskeringRight B).preimageIso
    (NatIso.ofComponents (fun _ => Pi.isoMk fun i => i.elim0) fun _ => funext fun i => i.elim0)⟩

variable {C : Type*} [Category* C] (V : hoCat (E.obj (1 : ℕ)) ⥤ C) [V.IsEquivalence]

omit hE in
/-- An object read at `⟨1⟩`, moved to `⟨m⟩` and back, is kept. -/
theorem nonempty_iso_id {m : SegalGamma} {f : @Quiver.Hom SegalGamma _ (1 : ℕ) m}
    {g : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (h : f ≫ g = 𝟙 _) :
    Nonempty ((V.inv ⋙ hoCat.map (E.map f)) ⋙ hoCat.map (E.map g) ⋙ V ≅ 𝟭 C) := by
  have e : hoCat.map (E.map f) ⋙ hoCat.map (E.map g) = 𝟭 _ := by
    rw [← hoCat.map_comp, ← E.map_comp, h, E.map_id, hoCat.map_id]
  have e' : (V.inv ⋙ hoCat.map (E.map f)) ⋙ hoCat.map (E.map g) ⋙ V =
      V.inv ⋙ (hoCat.map (E.map f) ⋙ hoCat.map (E.map g)) ⋙ V := rfl
  rw [e', e]
  exact ⟨V.asEquivalence.counitIso⟩

/-- An object read at `⟨1⟩` and moved through `⟨0⟩` becomes the unit `I`. -/
theorem nonempty_iso_const {m : SegalGamma} {f : @Quiver.Hom SegalGamma _ (1 : ℕ) m}
    {g : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (h : f ≫ g = SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ)) {I : C}
    {x : hoCat (E.obj (0 : ℕ))}
    (hI : Nonempty (V.obj ((hoCat.map (E.map (SegalGamma.unitHom (1 : ℕ)))).obj x) ≅ I)) :
    Nonempty ((V.inv ⋙ hoCat.map (E.map f)) ⋙ hoCat.map (E.map g) ⋙ V ≅
      (Functor.const C).obj I) := by
  have e : hoCat.map (E.map f) ⋙ hoCat.map (E.map g) =
      hoCat.map (E.map (SegalGamma.zeroHom (1 : ℕ))) ⋙
        hoCat.map (E.map (SegalGamma.unitHom (1 : ℕ))) := by
    rw [← hoCat.map_comp, ← E.map_comp, h, E.map_comp, hoCat.map_comp]
  have e' : (V.inv ⋙ hoCat.map (E.map f)) ⋙ hoCat.map (E.map g) ⋙ V =
      V.inv ⋙ (hoCat.map (E.map f) ⋙ hoCat.map (E.map g)) ⋙ V := rfl
  rw [e', e]
  obtain ⟨i⟩ := nonempty_iso_zero hE (V.inv ⋙ hoCat.map (E.map (SegalGamma.zeroHom (1 : ℕ))))
    ((Functor.const C).obj x)
  obtain ⟨j⟩ := hI
  exact ⟨Functor.isoWhiskerRight i (hoCat.map (E.map (SegalGamma.unitHom (1 : ℕ))) ⋙ V) ≪≫
    NatIso.ofComponents fun _ => j⟩

/-- The argument of Eckmann and Hilton for a symmetric monoidal Segal space `E` with an operation on
its values, given by factors `f`, `s` and products `c` at `⟨2⟩`, that all maps of `Γ` keep. -/
theorem nonempty_fold_iso_of_operation {I : C} {x : hoCat (E.obj (0 : ℕ))}
    (hI : Nonempty (V.obj ((hoCat.map (E.map (SegalGamma.unitHom (1 : ℕ)))).obj x) ≅ I))
    {m : C × C ⥤ C} (hr : Nonempty ((𝟭 C).prod' ((Functor.const C).obj I) ⋙ m ≅ 𝟭 C))
    (hl : Nonempty (((Functor.const C).obj I).prod' (𝟭 C) ⋙ m ≅ 𝟭 C)) {K : Type*} [Category* K]
    {f s c : K ⥤ hoCat (E.obj (2 : ℕ))} [(f.prod' s).IsEquivalence]
    (h : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ), Nonempty (c ⋙ hoCat.map (E.map g) ⋙ V ≅
      (f ⋙ hoCat.map (E.map g) ⋙ V).prod' (s ⋙ hoCat.map (E.map g) ⋙ V) ⋙ m)) :
    Nonempty (hoCat.map (E.map SegalGamma.fold) ⋙ V ≅
      (hoCat.map (E.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
        (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ m) := by
  obtain ⟨hf, hff⟩ := full_and_faithful_segalPair hE
  have : (V.prod V).IsEquivalence := (V.asEquivalence.prod V.asEquivalence).isEquivalence_functor
  have h₁ : ((hoCat.map (E.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
      (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)) ⋙ V)).Full :=
    inferInstanceAs ((hoCat.map (E.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (E.map (SegalGamma.segalMorphism 2 1))) ⋙ V.prod V).Full
  have h₂ : ((hoCat.map (E.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
      (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)) ⋙ V)).Faithful :=
    inferInstanceAs ((hoCat.map (E.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (E.map (SegalGamma.segalMorphism 2 1))) ⋙ V.prod V).Faithful
  have hfold : ∀ i : Fin 2, SegalGamma.insertion i ≫ SegalGamma.fold = 𝟙 _ := fun i => by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  exact nonempty_iso_prod'_comp hr hl (h _) (h _) (h _)
    (nonempty_iso_id V (SegalGamma.insertion_comp_segalMorphism_self 0))
    (nonempty_iso_const hE V (SegalGamma.insertion_comp_segalMorphism_of_ne Fin.zero_ne_one) hI)
    (nonempty_iso_id V (hfold 0))
    (nonempty_iso_const hE V
      (SegalGamma.insertion_comp_segalMorphism_of_ne Fin.zero_ne_one.symm) hI)
    (nonempty_iso_id V (SegalGamma.insertion_comp_segalMorphism_self 1))
    (nonempty_iso_id V (hfold 1))

end Gamma

section Fold

open FurtherTheory.FusionLoops.BraidedDualizability.Reading FurtherTheory.FusionLoops.HigherFusion

variable {C : Type*} [Category* C] {m : C × C ⥤ C}

/-- The functor of endomorphisms induced by a map keeps a composition that is read in a category. -/
theorem nonempty_composite_iso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)} (f : X ⟶ Y)
    {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) {V : hoCat (Y.homSpace y y) ⥤ C}
    (hV : Nonempty (hoCat.map (Y.compComposite y y y) ⋙ V ≅
      (hoCat.map (Y.compFirst y y y) ⋙ V).prod' (hoCat.map (Y.compSecond y y y) ⋙ V) ⋙ m)) :
    Nonempty (hoCat.map (X.compComposite x x x) ⋙ hoCat.map (homSpaceMapOfEq f h h) ⋙ V ≅
      (hoCat.map (X.compFirst x x x) ⋙ hoCat.map (homSpaceMapOfEq f h h) ⋙ V).prod'
        (hoCat.map (X.compSecond x x x) ⋙ hoCat.map (homSpaceMapOfEq f h h) ⋙ V) ⋙ m) := by
  obtain ⟨h₁, h₂, h₃⟩ := compSpaceMapTo_comp_sides f h h h
  have e : ∀ {a : Y.compSpace y y y ⟶ Y.homSpace y y} {a' : X.compSpace x x x ⟶ X.homSpace x x},
      compSpaceMapTo f h h h ≫ a = a' ≫ homSpaceMapOfEq f h h →
      hoCat.map a' ⋙ hoCat.map (homSpaceMapOfEq f h h) =
        hoCat.map (compSpaceMapTo f h h h) ⋙ hoCat.map a := fun h' => by
    rw [← hoCat.map_comp, ← hoCat.map_comp, h']
  rw [← Functor.assoc, ← Functor.assoc, ← Functor.assoc, e h₁, e h₂, e h₃]
  exact hV.map fun i => Functor.isoWhiskerLeft _ i

variable {M : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 2)} (hM : IsSymmetricMonoidal M)
  (cM : IsCompleteNFoldSegal (M.obj (2 : ℕ))) (b : ∀ m : SegalGamma, (M.obj m).Obj)
  (hb : ∀ {m m' : SegalGamma} (f : m ⟶ m'), objMap (M.map f) (b m) = b m')
  {V : hoCat ((M.obj (1 : ℕ)).homSpace (b (1 : ℕ)) (b (1 : ℕ))) ⥤ C} [V.IsEquivalence] {I : C}

include hM cM in
/-- Let `V` read the endomorphisms over `⟨1⟩` in a category with an operation `m` with unit, so that
composites go to products. Then it sends the monoidal product of two endomorphisms, the image under
the fold, to the product of their values, naturally. -/
theorem nonempty_fold_iso (hr : Nonempty ((𝟭 C).prod' ((Functor.const C).obj I) ⋙ m ≅ 𝟭 C))
    (hl : Nonempty (((Functor.const C).obj I).prod' (𝟭 C) ⋙ m ≅ 𝟭 C))
    (hI : Nonempty (V.obj (hoCat.mk ((M.obj (1 : ℕ)).idHom (b (1 : ℕ)))) ≅ I))
    (hV : Nonempty (hoCat.map ((M.obj (1 : ℕ)).compComposite (b (1 : ℕ)) (b (1 : ℕ)) (b (1 : ℕ))) ⋙
        V ≅
      (hoCat.map ((M.obj (1 : ℕ)).compFirst (b (1 : ℕ)) (b (1 : ℕ)) (b (1 : ℕ))) ⋙ V).prod'
        (hoCat.map ((M.obj (1 : ℕ)).compSecond (b (1 : ℕ)) (b (1 : ℕ)) (b (1 : ℕ))) ⋙ V) ⋙ m)) :
    Nonempty (hoCat.map (homSpaceMapOfEq (M.map SegalGamma.fold) (hb _) (hb _)) ⋙ V ≅
      (hoCat.map (homSpaceMapOfEq (M.map (SegalGamma.segalMorphism 2 0)) (hb _) (hb _)) ⋙ V).prod'
        (hoCat.map (homSpaceMapOfEq (M.map (SegalGamma.segalMorphism 2 1)) (hb _) (hb _)) ⋙ V) ⋙
          m) := by
  have := isEquivalence_sidesFunctor cM (b (2 : ℕ)) (b (2 : ℕ)) (b (2 : ℕ))
  have e := objMap_homSpaceMapOfEq_idHom (M.map (SegalGamma.unitHom (1 : ℕ)))
    (hb (SegalGamma.unitHom (1 : ℕ)))
  let x : hoCat ((M.obj (0 : ℕ)).homSpace (b (0 : ℕ)) (b (0 : ℕ))) :=
    hoCat.mk ((M.obj (0 : ℕ)).idHom (b (0 : ℕ)))
  have hx : Nonempty (V.obj ((hoCat.map (homSpaceMapOfEq (M.map (SegalGamma.unitHom (1 : ℕ)))
      (hb _) (hb _))).obj x) ≅ I) :=
    hI.map fun j => V.mapIso (eqToIso (congrArg hoCat.mk e)) ≪≫ j
  have hc := fun g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) =>
    nonempty_composite_iso (M.map g) (hb g) hV
  have key := @nonempty_fold_iso_of_operation (endGamma M b hb)
    (isSymmetricMonoidal_endGamma b hb hM) C _
  dsimp +instances only [endGamma] at key
  exact key V hx hr hl hc

end Fold

section Iteration

variable {n : ℕ}

section Identities

variable (M : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (b : ∀ l : SegalGamma, (M.obj l).Obj)
  (hb : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (M.map f) (b l) = b l')

/-- The identities of a family of objects that the maps of `Γ` keep. -/
def idFamily (l : SegalGamma) : ((endGamma M b hb).obj l).Obj :=
  (M.obj l).idHom (b l)

/-- The maps of `Γ` keep these identities. -/
theorem objMap_idFamily {l l' : SegalGamma} (f : l ⟶ l') :
    objMap ((endGamma M b hb).map f) (idFamily M b hb l) = idFamily M b hb l' :=
  objMap_homSpaceMapOfEq_idHom (M.map f) (hb f)

variable {M} in
/-- The endomorphisms of objects of complete values are complete. -/
theorem isCompleteNFoldSegal_endGamma (cM : ∀ l, IsCompleteNFoldSegal (M.obj l)) (l : SegalGamma) :
    IsCompleteNFoldSegal ((endGamma M b hb).obj l) :=
  (cM l).iteratedLooping 1 (b l)

variable {M b} in
/-- The endomorphisms of an object with a given identity are those of an object of the family. -/
theorem sigma_eq_idFamily {l : SegalGamma} {x : (M.obj l).Obj} {f : ((M.obj l).homSpace x x).Obj}
    (hx : x = b l) (hf : f = (M.obj l).idHom x) :
    (⟨(M.obj l).homSpace x x, f⟩ : Σ X : NUpleSimplicialSpace.{u} n, X.Obj) =
      ⟨(endGamma M b hb).obj l, idFamily M b hb l⟩ := by
  subst hx hf
  rfl

end Identities

section Iterated

variable (k : ℕ)

/-- The iterated loops at a family of objects that the maps of `Γ` keep. -/
def iteratedEndGamma (M : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (b : ∀ l : SegalGamma, (M.obj l).Obj)
    (hb : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (M.map f) (b l) = b l') :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj l := iteratedLooping k (M.obj l) (b l)
  map f := iteratedLoopingMap k (M.map f) (hb f)
  map_id l :=
    (iteratedLoopingMap_congr k (M.map_id l) _ rfl).trans (iteratedLoopingMap_id k _ _ rfl)
  map_comp f g :=
    (iteratedLoopingMap_congr k (M.map_comp f g) _
      (by
        rw [objMap, NatTrans.comp_app, NatTrans.comp_app]
        exact (congrArg _ (hb f)).trans (hb g))).trans (iteratedLoopingMap_comp k _ _ _ _ _)

/-- At the images of an object of the value at `⟨0⟩` these are the loops at the unit. -/
theorem loopGamma_eq_iteratedEndGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (e : (A.obj (0 : ℕ)).Obj) :
    loopGamma k A e = iteratedEndGamma k A (gammaBase A e) (objMap_map_gammaBase A e) :=
  rfl

/-- One more loop is an endomorphism to begin with. -/
theorem iteratedEndGamma_succ (M : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k + 1))
    (b : ∀ l : SegalGamma, (M.obj l).Obj)
    (hb : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (M.map f) (b l) = b l') :
    iteratedEndGamma (n := n) (k + 1) M b hb =
      iteratedEndGamma k (endGamma M b hb) (idFamily M b hb) (objMap_idFamily M b hb) :=
  rfl

/-- Single loops are endomorphisms. -/
theorem iteratedEndGamma_one (M : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (b : ∀ l : SegalGamma, (M.obj l).Obj)
    (hb : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (M.map f) (b l) = b l') :
    iteratedEndGamma 1 M b hb = endGamma M b hb :=
  rfl

end Iterated

end Iteration

end

end Checks.StateSpaceProduct
