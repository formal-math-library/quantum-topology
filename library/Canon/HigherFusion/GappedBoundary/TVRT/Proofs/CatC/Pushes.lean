/-
Functors that move the objects of displayed categories of families of linear categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexEdges
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexHom

/-!
# Moving the objects of families of linear categories

Right exact displayed functors commute with the functors that move objects. In the displayed
category of a family of linear categories the objects over a map to `⟨k⟩` are families of objects
over maps to `⟨1⟩`, and transformations between right exact functors on the objects over a map to
`⟨1⟩` are those between their restrictions along the functor that moves the objects over `⟨m⟩`.

## Main results

* `FurtherProofs.CatC.Displayed.PushFunctor.nonempty_iso_fib`
* `FurtherProofs.CatC.Displayed.IsRexFamily.isEquivalence_pi`
* `FurtherProofs.CatC.Displayed.IsRexFamily.bijective_whiskerLeft`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

section

variable {m : SegalGamma} {P : Type} [Preorder P] {W : Displayed m P}

/-- Two functors that are reached from the same objects by natural cocartesian morphisms are
isomorphic. -/
theorem exists_iso_of_isCocart {C : Type*} [Category* C] {i j : P} {h : i ≤ j} {k l : SegalGamma}
    {r : m ⟶ k} {g : k ⟶ l} {S : C ⥤ W.Fib i r} {A B : C ⥤ W.Fib j (r ≫ g)}
    {a : ∀ x, W.Hom h g (S.obj x) (A.obj x)} {b : ∀ x, W.Hom h g (S.obj x) (B.obj x)}
    (ha : ∀ x, W.IsCocart (a x)) (hb : ∀ x, W.IsCocart (b x))
    (hA : ∀ {x y} (f : x ⟶ y),
      (W.comp (S.map f) (a y) : W.Hom h g (S.obj x) (A.obj y)) = W.comp (a x) (A.map f))
    (hB : ∀ {x y} (f : x ⟶ y),
      (W.comp (S.map f) (b y) : W.Hom h g (S.obj x) (B.obj y)) = W.comp (b x) (B.map f)) :
    ∃ κ : A ≅ B, ∀ x, (W.comp (a x) (κ.hom.app x) : W.Hom h g (S.obj x) (B.obj x)) = b x := by
  choose u hu using fun x => exists_iso_comp_eq (h := h) (a := a x) (a' := b x)
    (fun g' z => ha x le_rfl g' z) (fun g' z => hb x le_rfl g' z)
  refine ⟨NatIso.ofComponents u fun {x y} f => (ha x le_rfl (𝟙 l) (B.obj y)).1 ?_, hu⟩
  have h₁ := (W.assoc (a x) (A.map f) (u y).hom).symm.trans
    ((comp_congr (hA f).symm (u y).hom).trans ((W.assoc (S.map f) (a y) (u y).hom).trans
      (comp_congr_right (S.map f) (hu y))))
  have h₂ := (W.assoc (a x) (u x).hom (B.map f)).symm.trans (comp_congr (hu x) (B.map f))
  exact h₁.trans ((hB f).trans h₂.symm)

end

variable {m : SegalGamma} {V V' : Displayed m (Fin 1)}

/-- Right exact displayed functors commute with the functors that move objects. -/
theorem PushFunctor.nonempty_iso_fib {i j : Fin 1} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ l} (π : V.PushFunctor h r g) (π' : V'.PushFunctor h r g) :
    Nonempty (RexHom.fib j (r ≫ g) ⋙ (Functor.whiskeringLeft _ _ _).obj π.functor ≅
      RexHom.fib i r ⋙ (Functor.whiskeringRight _ _ _).obj π'.functor) := by
  have nat {F G : RexHom V V'} (u : F ⟶ G) {x y : V.Fib i r} (f : x ⟶ y) :
      (V'.comp (V'.comp (u.app x) (G.map.map f)) (G.map.map (π.arrow y)) : V'.Hom h g _ _) =
        V'.comp (F.map.map (π.arrow x))
          (V'.comp (u.app (π.functor.obj x)) (G.map.map (π.functor.map f))) := by
    refine (V'.assoc (u.app x) (G.map.map f) (G.map.map (π.arrow y))).trans ?_
    refine (comp_congr_right (u.app x) ((G.map.map_comp f (π.arrow y)).symm.trans
      ((congrArg G.map.map (π.naturality f)).trans
        (G.map.map_comp (π.arrow x) (π.functor.map f))))).trans ?_
    refine (V'.assoc (u.app x) (G.map.map (π.arrow x)) (G.map.map (π.functor.map f))).symm.trans ?_
    exact (comp_congr (u.naturality (π.arrow x)) (G.map.map (π.functor.map f))).trans
      (V'.assoc (F.map.map (π.arrow x)) (u.app (π.functor.obj x)) (G.map.map (π.functor.map f)))
  obtain ⟨κ, -⟩ := exists_iso_of_isCocart (h := h) (g := g)
    (S := Functor.uncurry.obj (RexHom.fib (V := V) (V' := V') i r))
    (A := Functor.uncurry.obj (RexHom.fib j (r ≫ g) ⋙ (Functor.whiskeringLeft _ _ _).obj π.functor))
    (B := Functor.uncurry.obj (RexHom.fib i r ⋙ (Functor.whiskeringRight _ _ _).obj π'.functor))
    (a := fun x => x.1.map.map (π.arrow x.2)) (b := fun x => π'.arrow (x.1.map.obj x.2))
    (fun x => x.1.isRexMap.isCocart (π.isCocart x.2)) (fun x => π'.isCocart _)
    (fun f => nat f.1 f.2) (fun f => (π'.naturality _).trans
      (comp_congr_right _ (π'.functor.map_comp _ _)))
  exact ⟨Functor.fullyFaithfulUncurry.preimageIso κ⟩

/-- The objects over a map to `⟨k⟩` are families of `k` objects over maps to `⟨1⟩`. -/
theorem IsRexFamily.isEquivalence_pi (hV : V.IsRexFamily) {k : ℕ} {r : m ⟶ k}
    (π : ∀ j : Fin k, V.PushFunctor (le_refl 0) r (SegalGamma.segalMorphism k j)) :
    (Functor.pi' fun j => (π j).functor).IsEquivalence := by
  have bij (x y : V.Fib 0 r) : Function.Bijective
      fun (f : x ⟶ y) (j : Fin k) => (π j).functor.map f := by
    have h₁ := hV.bijective (r := r) (g := 𝟙 _) (x := x) (y := y) (fun j => (π j).arrow y)
      fun j => (π j).isCocart y
    have h₂ : Function.Bijective fun (b : ∀ j, (π j).functor.obj x ⟶ (π j).functor.obj y)
        (j : Fin k) => (V.comp ((π j).arrow x) (b j) :
          V.Hom (le_refl 0) (SegalGamma.segalMorphism k j) x ((π j).functor.obj y)) :=
      Function.Bijective.piMap fun j => (π j).isCocart x (le_refl 0) (𝟙 _) ((π j).functor.obj y)
    refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
    exact (congrArg Function.Bijective (funext fun b => funext fun j => (π j).naturality b)).mp h₁
  exact
    { faithful := ⟨fun h => (bij _ _).1 h⟩
      full := ⟨(bij _ _).2⟩
      essSurj := ⟨fun x => by
        obtain ⟨y, a, ha⟩ := hV.exists_obj x
        choose u hu using fun j => exists_iso_comp_eq (a := (π j).arrow y) (a' := a j)
          (fun g' z => (π j).isCocart y le_rfl g' z) (fun g' z => ha j le_rfl g' z)
        exact ⟨y, ⟨⟨fun j => (u j).hom, fun j => (u j).inv, funext fun j => (u j).hom_inv_id,
          funext fun j => (u j).inv_hom_id⟩⟩⟩⟩ }

/-- A functor on the objects over a map to `⟨1⟩` that preserves finite colimits and keeps scalars is
right exact. -/
theorem isRex_of_map_scal {g : m ⟶ (1 : ℕ)} [HasFiniteColimits (V.Fib 0 g)]
    [Preadditive (V.Fib 0 g)] [Linear ℂ (V.Fib 0 g)]
    (h : ∀ (x : V.Fib 0 g) (z : ℂ), z • 𝟙 x = V.scal x z) {E : Type*} [Category.{0} E]
    [Preadditive E] [Linear ℂ E] [HasFiniteColimits E] {T : V.Fib 0 g ⥤ E}
    [PreservesFiniteColimits T]
    (hT : ∀ (x : V.Fib 0 g) (z : ℂ), T.map (V.scal x z) = z • 𝟙 (T.obj x)) : IsRex T := by
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := V.Fib 0 g)
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := E)
  have := hasBinaryBiproducts_of_finite_biproducts (V.Fib 0 g)
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  refine ⟨T.additive_of_preservesBinaryBiproducts, ⟨fun {x y} f z => ?_⟩, inferInstance⟩
  have key : z • f = (z • 𝟙 x) ≫ f := by simp
  rw [key, T.map_comp, h, hT]
  simp

/-- Transformations of right exact functors on the objects over `g` are the transformations of their
restrictions along a functor that moves the objects over `⟨m⟩`. -/
theorem IsRexFamily.bijective_whiskerLeft (hV : V.IsRexFamily) {g : m ⟶ (1 : ℕ)}
    (γ : V.PushFunctor (le_refl 0) (𝟙 m) g) {E : Type 1} [Category.{0} E] [Preadditive E]
    [Linear ℂ E] [HasFiniteColimits E] {T T' : V.Fib 0 g ⥤ E} [PreservesFiniteColimits T]
    [PreservesFiniteColimits T'] (hT : ∀ (x : V.Fib 0 g) (z : ℂ), T.map (V.scal x z) = z • 𝟙 _)
    (hT' : ∀ (x : V.Fib 0 g) (z : ℂ), T'.map (V.scal x z) = z • 𝟙 _) :
    Function.Bijective fun t : T ⟶ T' => Functor.whiskerLeft γ.functor t := by
  obtain ⟨_, _, h, hq⟩ := hV.exists_isKelly
  obtain ⟨π, γ', q, ⟨e⟩, hq⟩ := hq (𝟙 m) g
  obtain ⟨e'⟩ := γ'.nonempty_iso γ
  have := hV.hasFiniteColimits g
  have := hV.isEquivalence_pi π
  let F := (Functor.whiskeringLeft _ _ E).obj (Functor.pi' fun j => (π j).functor)
  have h₁ : Function.Bijective fun t : T ⟶ T' => Functor.whiskerLeft q t :=
    Function.bijective_iff_existsUnique _ |>.2
      (hq.existsUnique (isRex_of_map_scal h hT) (isRex_of_map_scal h hT'))
  have h₂ : Function.Bijective (F.map (X := q ⋙ T) (Y := q ⋙ T')) :=
    ⟨F.map_injective, F.map_surjective⟩
  have h₃ := ((Functor.isoWhiskerRight (e ≪≫ e') T).homCongr
    (Functor.isoWhiskerRight (e ≪≫ e') T')).bijective
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp (h₃.comp (h₂.comp h₁))
  ext x
  exact (Iso.inv_comp_eq (T.mapIso ((e ≪≫ e').app x))).2 (t.naturality _).symm

/-- The same for isomorphisms. -/
theorem IsRexFamily.exists_iso_whiskerLeft (hV : V.IsRexFamily) {g : m ⟶ (1 : ℕ)}
    (γ : V.PushFunctor (le_refl 0) (𝟙 m) g) {E : Type 1} [Category.{0} E] [Preadditive E]
    [Linear ℂ E] [HasFiniteColimits E] {T T' : V.Fib 0 g ⥤ E} [PreservesFiniteColimits T]
    [PreservesFiniteColimits T'] (hT : ∀ (x : V.Fib 0 g) (z : ℂ), T.map (V.scal x z) = z • 𝟙 _)
    (hT' : ∀ (x : V.Fib 0 g) (z : ℂ), T'.map (V.scal x z) = z • 𝟙 _)
    (β : γ.functor ⋙ T ≅ γ.functor ⋙ T') :
    ∃ c : T ≅ T', Functor.whiskerLeft γ.functor c.hom = β.hom := by
  obtain ⟨c, hc⟩ := (hV.bijective_whiskerLeft γ hT hT').2 β.hom
  obtain ⟨d, hd⟩ := (hV.bijective_whiskerLeft γ hT' hT).2 β.inv
  refine ⟨⟨c, d, (hV.bijective_whiskerLeft γ hT hT).1 ?_,
    (hV.bijective_whiskerLeft γ hT' hT').1 ?_⟩, hc⟩
  · exact (Functor.whiskerLeft_comp _ c d).trans ((congrArg₂ (· ≫ ·) hc hd).trans β.hom_inv_id)
  · exact (Functor.whiskerLeft_comp _ d c).trans ((congrArg₂ (· ≫ ·) hd hc).trans β.inv_hom_id)

end FurtherProofs.CatC.Displayed
