/-
Values at morphisms of families of half planes, and how generators act on them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Morphisms
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Value
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Chains
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Universal

/-!
# Values at morphisms and their behaviour under generators

A cocone gives to a morphism from `m` to `n` half planes a functor from `m`-tuples to `n`-tuples:
in each target the value at the sources sent there.  It is functorial in paths of morphisms.
Renumberings, splittings and forgettings before a morphism act on it through the operations of the
cocone in the coordinate they touch.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.Val σ m n`: the values at morphisms.
* `HalfPlane.precompIso`: a comparison of values along precomposition, from cells in each target.
* `HalfPlane.inertIso`, `HalfPlane.pairIso`, `HalfPlane.dropIso`: those of the generators.
* `HalfPlane.idIso`: the value at the identity.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE

/-- The sources sent to a target. -/
abbrev Fibre {m n : ℕ} (p : Fin m → Option (Fin n)) (j : Fin n) : Type :=
  {i : Fin m // p i = some j}

/-- A functor on the groupoid of a space sends equal paths to equal morphisms, up to casts. -/
theorem map_path_congr {X : Type*} [TopologicalSpace X] {C : Type*} [Category C]
    (G : FundamentalGroupoid X ⥤ C) {a b a' b' : X} (P : Path a b) (P' : Path a' b')
    (h : ∀ t, P t = P' t) :
    G.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk P) =
      eqToHom (congrArg (fun x => G.obj ⟨x⟩) (P.source.symm.trans ((h 0).trans P'.source))) ≫
        G.map (X := ⟨a'⟩) (Y := ⟨b'⟩) (Path.Homotopic.Quotient.mk P') ≫
        eqToHom (congrArg (fun x => G.obj ⟨x⟩)
          (P.target.symm.trans ((h 1).trans P'.target))).symm := by
  obtain rfl : a = a' := P.source.symm.trans ((h 0).trans P'.source)
  obtain rfl : b = b' := P.target.symm.trans ((h 1).trans P'.target)
  obtain rfl : P = P' := Path.ext (funext h)
  simp

/-- Casts back and forth cancel around a morphism. -/
theorem eqToHom_conj_conj {C : Type*} [Category C] {a b c d : C} (f : a ⟶ b) (h₁ : a = c)
    (h₂ : c = a) (h₃ : b = d) (h₄ : d = b) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ = f := by
  subst h₁ h₃
  simp

namespace Mor

variable {m n : ℕ} (p : Fin m → Option (Fin n))

/-- The discs of a morphism with a given index. -/
def fibreMap : C(Mor m n, ∀ j, Emb (Fibre p j)) where
  toFun f := if h : f.index = p then h ▸ f.2 else fun _ => Classical.arbitrary _
  continuous_toFun := continuous_sigma fun q => by
    by_cases h : q = p
    · subst h
      simp only [dite_true]
      exact continuous_id
    · simp only [dif_neg h]
      exact continuous_const

@[simp]
theorem fibreMap_mk (F : ∀ j, Emb (Fibre p j)) : fibreMap p ⟨p, F⟩ = F :=
  dif_pos (c := Mor.index (⟨p, F⟩ : Mor m n) = p) rfl

/-- A morphism is its index and its discs. -/
theorem mk_fibreMap {f : Mor m n} (h : f.index = p) : (⟨p, fibreMap p f⟩ : Mor m n) = f := by
  obtain ⟨q, F⟩ := f
  obtain rfl : q = p := h
  rw [fibreMap_mk]

variable {p}

/-- A path of morphisms between morphisms of one index stays among them. -/
theorem exists_path {F G : ∀ j, Emb (Fibre p j)}
    (γ : Path (⟨p, F⟩ : Mor m n) ⟨p, G⟩) :
    ∃ P : Path F G, P.map continuous_sigmaMk = γ :=
  ⟨(γ.map (fibreMap p).continuous).cast (fibreMap_mk p F).symm (fibreMap_mk p G).symm,
    Path.ext (funext fun t => mk_fibreMap p (index_path γ t))⟩

end Mor

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E orientation)

variable {l m n r s : ℕ}

/-- The values in one target at morphisms of one index. -/
def fibreValue (p : Fin m → Option (Fin n)) (j : Fin n) :
    FundamentalGroupoid (∀ j, Emb (Fibre p j)) ⥤ (Fin m → A) ⥤ E :=
  FundamentalGroupoid.map ⟨fun F => F j, continuous_apply j⟩ ⋙ value σ (Fibre p j) ⋙
    (Functor.whiskeringLeft _ _ E).obj (Pi.comap (fun _ : Fin m => A) Subtype.val)

/-- The values at morphisms of one index. -/
def compVal (p : Fin m → Option (Fin n)) :
    FundamentalGroupoid (∀ j, Emb (Fibre p j)) ⥤ (Fin m → A) ⥤ (Fin n → E) where
  obj F := Functor.pi' fun j => (fibreValue σ p j).obj F
  map γ :=
    { app := fun X j => ((fibreValue σ p j).map γ).app X
      naturality := fun _ _ f => funext fun j => ((fibreValue σ p j).map γ).naturality f }
  map_id F := by
    refine NatTrans.ext (funext fun X => funext fun j => ?_)
    exact congr_app ((fibreValue σ p j).map_id F) X
  map_comp γ δ := by
    refine NatTrans.ext (funext fun X => funext fun j => ?_)
    exact congr_app ((fibreValue σ p j).map_comp γ δ) X

/-- The values at morphisms of one index at a morphism known to have it. -/
theorem compVal_fibreMap {p : Fin m → Option (Fin n)} {f : FundamentalGroupoid (Mor m n)}
    (h : f.as.index = p) :
    (FundamentalGroupoid.map (Mor.fibreMap p) ⋙ compVal σ p).obj f =
      (compVal σ f.as.index).obj ⟨f.as.2⟩ := by
  obtain ⟨⟨q, F⟩⟩ := f
  obtain rfl : q = p := h
  exact congrArg (fun G => (compVal σ q).obj ⟨G⟩) (Mor.fibreMap_mk q F)

/-- The morphism of values along a class of paths, computed at an index. -/
def valMap {f g : FundamentalGroupoid (Mor m n)} (γ : f ⟶ g) {p : Fin m → Option (Fin n)}
    (hf : f.as.index = p) (hg : g.as.index = p) :
    (compVal σ f.as.index).obj ⟨f.as.2⟩ ⟶ (compVal σ g.as.index).obj ⟨g.as.2⟩ :=
  eqToHom (compVal_fibreMap σ hf).symm ≫
    (FundamentalGroupoid.map (Mor.fibreMap p) ⋙ compVal σ p).map γ ≫
      eqToHom (compVal_fibreMap σ hg)

/-- It does not depend on the name of the index. -/
theorem valMap_congr {f g : FundamentalGroupoid (Mor m n)} (γ : f ⟶ g)
    {p p' : Fin m → Option (Fin n)} (hf : f.as.index = p) (hg : g.as.index = p)
    (hf' : f.as.index = p') (hg' : g.as.index = p') :
    valMap σ γ hf hg = valMap σ γ hf' hg' := by
  obtain rfl : p = p' := hf.symm.trans hf'
  rfl

/-- A morphism of the groupoid keeps the index. -/
theorem index_eq_of_hom {f g : FundamentalGroupoid (Mor m n)} (γ : f ⟶ g) :
    g.as.index = f.as.index := by
  induction γ using Quotient.inductionOn with
  | h P => exact (Mor.index_eq_of_joined ⟨P⟩).symm

/-- The values at morphisms: in each target the value at the sources sent there. -/
def Val (m n : ℕ) : FundamentalGroupoid (Mor m n) ⥤ (Fin m → A) ⥤ (Fin n → E) where
  obj f := (compVal σ f.as.index).obj ⟨f.as.2⟩
  map γ := valMap σ γ rfl (index_eq_of_hom γ)
  map_id f := by
    rw [valMap, CategoryTheory.Functor.map_id]
    simp
  map_comp {f g h} γ δ := by
    rw [valMap_congr σ δ rfl (index_eq_of_hom δ) (index_eq_of_hom γ)
      (index_eq_of_hom (γ ≫ δ))]
    rw [valMap, valMap, valMap, Functor.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The values along a path inside one index. -/
theorem Val_map_mk {p : Fin m → Option (Fin n)} {F G : ∀ j, Emb (Fibre p j)} (P : Path F G) :
    (Val σ m n).map (X := ⟨⟨p, F⟩⟩) (Y := ⟨⟨p, G⟩⟩)
        (Path.Homotopic.Quotient.mk (P.map continuous_sigmaMk)) =
      (compVal σ p).map (X := ⟨F⟩) (Y := ⟨G⟩) (Path.Homotopic.Quotient.mk P) := by
  show eqToHom _ ≫ (compVal σ p).map (X := ⟨Mor.fibreMap p ⟨p, F⟩⟩) (Y := ⟨Mor.fibreMap p ⟨p, G⟩⟩)
      (Path.Homotopic.Quotient.mk ((P.map continuous_sigmaMk).map (Mor.fibreMap p).continuous)) ≫
    eqToHom _ = _
  rw [map_path_congr (compVal σ p)
    ((P.map continuous_sigmaMk).map (Mor.fibreMap p).continuous) P
    fun t => Mor.fibreMap_mk p (P t)]
  exact eqToHom_conj_conj _ _ _ _ _

/-- The values along a path inside one index, in one target. -/
theorem Val_map_app {p : Fin m → Option (Fin n)} {F G : ∀ j, Emb (Fibre p j)} (P : Path F G)
    (X : Fin m → A) (j : Fin n) :
    ((Val σ m n).map (X := ⟨⟨p, F⟩⟩) (Y := ⟨⟨p, G⟩⟩)
        (Path.Homotopic.Quotient.mk (P.map continuous_sigmaMk))).app X j =
      (valueTransport σ (P.map (continuous_apply j)) (fun i : Fibre p j => X i.1)).hom :=
  congrArg (fun t => t.app X j) (Val_map_mk σ P)

section Precomp

variable (a : Mor l m) (L : (Fin l → A) ⥤ (Fin m → A))

/-- The discs in one target after precomposition, at morphisms of one index. -/
def compAt (q : Fin m → Option (Fin n)) (x : Fin n) :
    C(∀ x, Emb (Fibre q x), Emb (Fibre (fun i => (a.index i).bind q) x)) :=
  (Emb.select (Mor.mid a.index q x) (Mor.injective_mid _ _ x)).comp
    (Emb.substitute.comp ((⟨fun G => G x, continuous_apply x⟩ : C(∀ x, Emb (Fibre q x), _)).prodMk
      (.const _ fun j => a.2 j.1)))

/-- The discs after precomposition, at morphisms of one index. -/
def compFibre (q : Fin m → Option (Fin n)) :
    C(∀ x, Emb (Fibre q x), ∀ x, Emb (Fibre (fun i => (a.index i).bind q) x)) :=
  .pi (compAt a q)

/-- A comparison of values along precomposition from comparisons in each target, natural in the
labels and compatible with transport. -/
def precompIso
    (c : ∀ (q : Fin m → Option (Fin n)) (G : ∀ x, Emb (Fibre q x)) (x : Fin n) (X : Fin l → A),
      valueObj σ (compAt a q x G) (fun i => X i.1) ≅
        valueObj σ (G x) (fun i : Fibre q x => L.obj X i.1))
    (hnat : ∀ q G x {X Y : Fin l → A} (f : X ⟶ Y),
      ((value σ _).obj ⟨compAt a q x G⟩).map
          (X := fun i => X i.1) (Y := fun i => Y i.1) (fun i => f i.1) ≫ (c q G x Y).hom =
        (c q G x X).hom ≫ ((value σ _).obj ⟨G x⟩).map
          (X := fun i : Fibre q x => L.obj X i.1) (Y := fun i : Fibre q x => L.obj Y i.1)
          (fun i => L.map f i.1))
    (htr : ∀ q {F G : ∀ x, Emb (Fibre q x)} (P : Path F G) x X,
      valueTransport σ (P.map (compAt a q x).continuous) (fun i => X i.1) ≪≫ c q G x X =
        c q F x X ≪≫
          valueTransport σ (P.map (continuous_apply x)) (fun i : Fibre q x => L.obj X i.1)) :
    FundamentalGroupoid.map (Mor.preMap a) ⋙ Val σ l n ≅
      Val σ m n ⋙ (Functor.whiskeringLeft _ _ _).obj L :=
  NatIso.ofComponents
    (fun g => NatIso.ofComponents (fun X => Pi.isoMk fun x => c g.as.1 g.as.2 x X)
      fun f => funext fun x => hnat g.as.1 g.as.2 x f)
    (by
      rintro ⟨⟨q, F⟩⟩ ⟨⟨q', G⟩⟩ γ
      induction γ using Quotient.inductionOn with
      | h γ =>
        obtain rfl : q = q' := Mor.index_eq_of_joined ⟨γ⟩
        obtain ⟨P, rfl⟩ := Mor.exists_path γ
        refine NatTrans.ext (funext fun X => funext fun x => ?_)
        have hl := Val_map_app σ (P.map (compFibre a q).continuous) X x
        have hr := Val_map_app σ P (L.obj X) x
        show ((Val σ l n).map (X := ⟨⟨fun i => (a.index i).bind q, compFibre a q F⟩⟩)
            (Y := ⟨⟨fun i => (a.index i).bind q, compFibre a q G⟩⟩) (Path.Homotopic.Quotient.mk
              ((P.map (compFibre a q).continuous).map continuous_sigmaMk))).app X x ≫
              (c q G x X).hom =
          (c q F x X).hom ≫
            ((Val σ m n).map (X := ⟨⟨q, F⟩⟩) (Y := ⟨⟨q, G⟩⟩)
              (Path.Homotopic.Quotient.mk (P.map continuous_sigmaMk))).app
              (L.obj X) x
        rw [hl, hr]
        exact congrArg Iso.hom (htr q P x X))

end Precomp

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- A square of tuples with casts commutes if the entries agree. -/
theorem pi_square {ι : Type} {X X' Y Y' : ι → A} (g : X ⟶ Y) (f : X' ⟶ Y') (hX : X = X')
    (hY : Y = Y') (h : ∀ i, HEq (g i) (f i)) : g ≫ eqToHom hY = eqToHom hX ≫ f := by
  subst hX hY
  obtain rfl : g = f := funext fun i => eq_of_heq (h i)
  simp

/-- The discs after precomposition, disc by disc. -/
theorem compAt_apply (a : Mor l m) (q : Fin m → Option (Fin n)) (x : Fin n)
    (G : ∀ x, Emb (Fibre q x)) (i : Fibre (fun i => (a.index i).bind q) x) {j : Fin m}
    (hj : a.index i.1 = some j) (hx : q j = some x) (z : PlaneDisc) :
    (compAt a q x G).1 (i, z) = (G x).1 (⟨j, hx⟩, toDisc (a.disc i.1 j hj z)) :=
  Mor.disc_comp a ⟨q, G⟩ hj hx i.2 z

/-- Reindexing is natural in labels given up to equality. -/
theorem reindex_natural_of_eq {K L : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
    [TopologicalSpace L] [DiscreteTopology L] [Finite L] (u : L ≃ K) {e : Emb K} {e' : Emb L}
    (he : e' = Emb.select u u.injective e) {X Y : K → A} {X' Y' : L → A} (hX : X' = X ∘ u)
    (hY : Y' = Y ∘ u) (g : X' ⟶ Y') (f : X ⟶ Y)
    (h : ∀ i, g i ≫ eqToHom (congrFun hY i) = eqToHom (congrFun hX i) ≫ f (u i)) :
    ((value σ L).obj ⟨e'⟩).map g ≫ (reindex σ u he hY).hom =
      (reindex σ u he hX).hom ≫ ((value σ K).obj ⟨e⟩).map f := by
  subst hX hY
  obtain rfl : g = fun i => f (u i) := funext fun i => by simpa using h i
  exact reindex_natural σ u he f

section Inert

variable (p : Fin l → Option (Fin m)) (h : Mor.IsInert p)

/-- The source of a target kept whole. -/
abbrev source (j : Fin m) : Fin l :=
  (h j).choose

/-- The labels after renumbering. -/
abbrev inertLabel : (Fin l → A) ⥤ (Fin m → A) :=
  Pi.comap (fun _ : Fin l => A) (source p h)

/-- Sources and targets of a renumbering correspond in each target of what follows. -/
def inertEquiv (q : Fin m → Option (Fin n)) (x : Fin n) :
    Fibre (fun i => (p i).bind q) x ≃ Fibre q x where
  toFun i := (Mor.mid p q x i).1
  invFun j := ⟨source p h j.1, by simp only [(h j.1).choose_spec.1, Option.bind_some, j.2]⟩
  left_inv i := Subtype.ext
    (((h (Mor.mid p q x i).1.1).choose_spec.2 i.1 (Mor.mid p q x i).2.2).symm)
  right_inv j := congrArg Sigma.fst (Mor.mid_eq _ (h j.1).choose_spec.1 j.2)

theorem compAt_inert (q : Fin m → Option (Fin n)) (x : Fin n) (G : ∀ x, Emb (Fibre q x)) :
    compAt (Mor.inert p h) q x G =
      Emb.select (inertEquiv p h q x) (inertEquiv p h q x).injective (G x) :=
  Emb.ext' fun i z => (compAt_apply _ q x G i (Mor.mid p q x i).2.2 (Mor.mid p q x i).1.2 z).trans
    (congrArg (fun w => (G x).1 ((Mor.mid p q x i).1, w)) (toDisc.apply_symm_apply z))

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem inertLabel_eq (q : Fin m → Option (Fin n)) (x : Fin n) (X : Fin l → A) :
    (fun i : Fibre (fun i => (p i).bind q) x => X i.1) =
      (fun j : Fibre q x => (inertLabel p h).obj X j.1) ∘ inertEquiv p h q x :=
  funext fun i => congrArg X
    ((h (Mor.mid p q x i).1.1).choose_spec.2 i.1 (Mor.mid p q x i).2.2)

/-- Renumbering before a morphism, in one target. -/
def inertCell (q : Fin m → Option (Fin n)) (G : ∀ x, Emb (Fibre q x)) (x : Fin n)
    (X : Fin l → A) :
    valueObj σ (compAt (Mor.inert p h) q x G) (fun i => X i.1) ≅
      valueObj σ (G x) (fun j : Fibre q x => (inertLabel p h).obj X j.1) :=
  reindex σ (inertEquiv p h q x) (compAt_inert p h q x G) (inertLabel_eq p h q x X)

/-- Renumbering before morphisms. -/
def inertIso :
    FundamentalGroupoid.map (Mor.preMap (Mor.inert p h)) ⋙ Val σ l n ≅
      Val σ m n ⋙ (Functor.whiskeringLeft _ _ _).obj (inertLabel p h) :=
  precompIso σ _ _ (inertCell σ p h)
    (fun q G x X Y f => by
      refine reindex_natural_of_eq σ _ _ _ _
        (fun i : Fibre (fun i => (p i).bind q) x => f i.1)
        (fun j : Fibre q x => (inertLabel p h).map f j.1) fun i => ?_
      have key : ∀ {a b : Fin l} (e : a = b), f a ≫ eqToHom (congrArg Y e) =
          eqToHom (congrArg X e) ≫ f b := fun e => by subst e; simp
      exact key ((h (Mor.mid p q x i).1.1).choose_spec.2 i.1 (Mor.mid p q x i).2.2))
    (fun q _ _ P x X => reindex_transport σ _ (P.map (continuous_apply x))
      (P.map (compAt (Mor.inert p h) q x).continuous) (fun t => compAt_inert p h q x (P t)) _ _
      (inertLabel_eq p h q x X))

/-- Renumbering before a morphism, at its coordinates. -/
theorem inertIso_hom_app (q : Fin m → Option (Fin n)) (G : ∀ x, Emb (Fibre q x))
    (X : Fin l → A) (x : Fin n) :
    ((inertIso σ p h).hom.app ⟨⟨q, G⟩⟩).app X x = (inertCell σ p h q G x X).hom :=
  rfl

end Inert

/-- A numbering of all the places from one of all but the first, which belongs to them. -/
def consEquiv (P : Fin (r + 1) → Prop) (h : P 0) (ν : Fin s ≃ {j : Fin r // P j.succ}) :
    Fin (s + 1) ≃ {j // P j} where
  toFun := Fin.cons ⟨0, h⟩ fun i => ⟨(ν i).1.succ, (ν i).2⟩
  invFun j := Fin.cases (motive := fun j => P j → Fin (s + 1)) (fun _ => 0)
    (fun i hi => (ν.symm ⟨i, hi⟩).succ) j.1 j.2
  left_inv i := Fin.cases rfl (fun i => congrArg Fin.succ (ν.symm_apply_apply i)) i
  right_inv j := by
    obtain ⟨j, hj⟩ := j
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact Subtype.ext (congrArg (fun w => w.1.succ) (ν.apply_symm_apply ⟨j, hj⟩))

/-- Renumbering all but the first. -/
theorem consEquiv_trans (P : Fin (r + 1) → Prop) (h : P 0) (τ : Equiv.Perm (Fin s))
    (ν : Fin s ≃ {j : Fin r // P j.succ}) :
    consEquiv P h (τ.trans ν) = (fixFirst τ).trans (consEquiv P h ν) :=
  Equiv.ext fun i => by
    induction i using Fin.cases <;> rfl

section Pair

variable (r) (q : Fin (r + 1) → Option (Fin n)) (x : Fin n)

/-- The morphism splitting the first disc. -/
abbrev pairMor : Mor (r + 2) (r + 1) :=
  Mor.ofConfig (DiscConfiguration.pair r)

/-- The numbering of the sources in the target of the split disc. -/
def pairNumbering (hx : q 0 = some x) (ν : Fin s ≃ {j : Fin r // q j.succ = some x}) :
    Fin (s + 2) ≃ Fibre (fun i => ((pairMor r).index i).bind q) x :=
  consEquiv (fun i => ((pairMor r).index i).bind q = some x) hx
    (consEquiv (fun i : Fin (r + 1) => ((pairMor r).index i.succ).bind q = some x) hx ν)

/-- The numbering of the larger discs in the target of the split disc. -/
abbrev firstNumbering (hx : q 0 = some x) (ν : Fin s ≃ {j : Fin r // q j.succ = some x}) :
    Fin (s + 1) ≃ Fibre q x :=
  consEquiv (fun j => q j = some x) hx ν

theorem compAt_pair (hx : q 0 = some x) (ν : Fin s ≃ {j : Fin r // q j.succ = some x})
    (G : ∀ x, Emb (Fibre q x)) :
    numbered (pairNumbering r q x hx ν) (compAt (pairMor r) q x G) =
      (DiscConfiguration.pair s).precomp (numbered (firstNumbering r q x hx ν) (G x)) :=
  Emb.ext' fun i z => by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    all_goals
      refine (compAt_apply _ q x G _ rfl ?_ z).trans ?_
      · first | exact hx | exact (ν i).2
      exact congrArg (fun w => (G x).1 (_, w)) (toDisc.apply_symm_apply _)

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem pairLabel_eq (hx : q 0 = some x) (ν : Fin s ≃ {j : Fin r // q j.succ = some x})
    (X : Fin (r + 2) → A) :
    (DiscTuple.merge A s).obj
        ((fun i : Fibre (fun i => ((pairMor r).index i).bind q) x => X i.1) ∘
          pairNumbering r q x hx ν) =
      (fun j : Fibre q x => (DiscTuple.merge A r).obj X j.1) ∘ firstNumbering r q x hx ν :=
  funext (Fin.cases rfl fun _ => rfl)

/-- Away from the target of the split disc the sources correspond. -/
def pairEquiv (hx : ¬q 0 = some x) :
    Fibre (fun i => ((pairMor r).index i).bind q) x ≃ Fibre q x where
  toFun i := (Mor.mid (pairMor r).index q x i).1
  invFun j := ⟨j.1.succ, j.2⟩
  left_inv := by
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact absurd hi hx
    | succ i => rfl
  right_inv _ := rfl

theorem compAt_pair_of_ne (hx : ¬q 0 = some x) (G : ∀ x, Emb (Fibre q x)) :
    compAt (pairMor r) q x G =
      Emb.select (pairEquiv r q x hx) (pairEquiv r q x hx).injective (G x) :=
  Emb.ext' fun i z => by
    obtain ⟨i, hi⟩ := i
    induction i using Fin.cases with
    | zero => exact absurd hi hx
    | succ i =>
      induction i using Fin.cases with
      | zero => exact absurd hi hx
      | succ i =>
        refine (compAt_apply _ q x G _ rfl hi z).trans ?_
        exact congrArg (fun w => (G x).1 (⟨i.succ, hi⟩, w)) ((toDisc.apply_symm_apply _).trans
          (Subtype.ext (show ((0 : ℂ) + 1 * (z : ℂ)) = z by ring)))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem pairLabel_eq_of_ne (hx : ¬q 0 = some x) (X : Fin (r + 2) → A) :
    (fun i : Fibre (fun i => ((pairMor r).index i).bind q) x => X i.1) =
      (fun j : Fibre q x => (DiscTuple.merge A r).obj X j.1) ∘ pairEquiv r q x hx := by
  funext ⟨i, hi⟩
  induction i using Fin.cases with
  | zero => exact absurd hi hx
  | succ i =>
    induction i using Fin.cases with
    | zero => exact absurd hi hx
    | succ i => rfl

/-- Splitting the first disc before a morphism, in one target. -/
def pairCell (G : ∀ x, Emb (Fibre q x)) (X : Fin (r + 2) → A) :
    valueObj σ (compAt (pairMor r) q x G) (fun i => X i.1) ≅
      valueObj σ (G x) (fun j : Fibre q x => (DiscTuple.merge A r).obj X j.1) :=
  if hx : q 0 = some x then
    opAt σ (fuseOp σ _).op (pairNumbering r q x hx (numbering _))
      (firstNumbering r q x hx (numbering _)) (compAt_pair r q x hx (numbering _) G)
      (pairLabel_eq r q x hx (numbering _) X)
  else
    reindex σ (pairEquiv r q x hx) (compAt_pair_of_ne r q x hx G) (pairLabel_eq_of_ne r q x hx X)

/-- In the target of the split disc it is the splitting, at any numbering of the others. -/
theorem pairCell_pos (hx : q 0 = some x) (ν : Fin s ≃ {j : Fin r // q j.succ = some x})
    (G : ∀ x, Emb (Fibre q x)) (X : Fin (r + 2) → A) :
    pairCell σ r q x G X = opAt σ (fuseOp σ s).op (pairNumbering r q x hx ν)
      (firstNumbering r q x hx ν) (compAt_pair r q x hx ν G) (pairLabel_eq r q x hx ν X) := by
  obtain ⟨τ, rfl⟩ : ∃ τ : Fin s ≃ Fin (Nat.card {j : Fin r // q j.succ = some x}),
      ν = τ.trans (numbering _) :=
    ⟨ν.trans (numbering _).symm, Equiv.ext fun i => by simp⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨τ⟩
  have hq : pairNumbering r q x hx (τ.trans (numbering _)) =
      (fixFirst (fixFirst τ)).trans (pairNumbering r q x hx (numbering _)) :=
    (congrArg (consEquiv _ hx) (consEquiv_trans _ hx τ _)).trans (consEquiv_trans _ hx _ _)
  exact (dif_pos hx).trans ((opAt_congr σ _ hq (consEquiv_trans _ hx τ _) _ _).trans
    (opAt_slide σ _ (σ.fuseOperation_slides τ) _ _ _ _ _ _)).symm

/-- Elsewhere it is the renumbering. -/
theorem pairCell_neg (hx : ¬q 0 = some x) (G : ∀ x, Emb (Fibre q x)) (X : Fin (r + 2) → A) :
    pairCell σ r q x G X = reindex σ (pairEquiv r q x hx) (compAt_pair_of_ne r q x hx G)
      (pairLabel_eq_of_ne r q x hx X) :=
  dif_neg hx

omit q x in
/-- Splitting the first disc before morphisms. -/
def pairIso :
    FundamentalGroupoid.map (Mor.preMap (pairMor r)) ⋙ Val σ (r + 2) n ≅
      Val σ (r + 1) n ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r) :=
  precompIso σ _ _ (fun q G x X => pairCell σ r q x G X)
    (fun q G x X Y f => by
      by_cases hx : q 0 = some x
      · rw [pairCell_pos σ r q x hx (numbering _) G, pairCell_pos σ r q x hx (numbering _) G]
        exact opAt_natural σ _ _ _ _ _ _ _ _
          (pi_square _ _ _ _ (Fin.cases HEq.rfl fun _ => HEq.rfl))
      · rw [pairCell_neg σ r q x hx G, pairCell_neg σ r q x hx G]
        refine reindex_natural_of_eq σ _ _ _ _ _ _ fun ⟨i, hi⟩ => ?_
        induction i using Fin.cases with
        | zero => exact absurd hi hx
        | succ i =>
          induction i using Fin.cases with
          | zero => exact absurd hi hx
          | succ i => exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun q _ _ P x X => by
      by_cases hx : q 0 = some x
      · rw [pairCell_pos σ r q x hx (numbering _), pairCell_pos σ r q x hx (numbering _)]
        exact opAt_transport σ _ _ _ (P.map (continuous_apply x))
          (P.map (compAt (pairMor r) q x).continuous)
          (fun t => compAt_pair r q x hx (numbering _) (P t)) _ _ _
      · rw [pairCell_neg σ r q x hx, pairCell_neg σ r q x hx]
        exact reindex_transport σ _ (P.map (continuous_apply x))
          (P.map (compAt (pairMor r) q x).continuous)
          (fun t => compAt_pair_of_ne r q x hx (P t)) _ _ _)

/-- Splitting before a morphism, at its coordinates. -/
theorem pairIso_hom_app (G : ∀ x, Emb (Fibre q x)) (X : Fin (r + 2) → A) :
    ((pairIso σ r).hom.app ⟨⟨q, G⟩⟩).app X x = (pairCell σ r q x G X).hom :=
  rfl

end Pair

section Drop

variable (r) (q : Fin (r + 1) → Option (Fin n)) (x : Fin n)

/-- The morphism forgetting the first disc. -/
abbrev dropMor : Mor r (r + 1) :=
  Mor.ofConfig (DiscConfiguration.drop r)

/-- The numbering of the sources in the target of the forgotten disc. -/
abbrev dropNumbering (ν : Fin s ≃ {j : Fin r // q j.succ = some x}) :
    Fin s ≃ Fibre (fun i => ((dropMor r).index i).bind q) x :=
  ν

theorem compAt_drop (hx : q 0 = some x) (ν : Fin s ≃ {j : Fin r // q j.succ = some x})
    (G : ∀ x, Emb (Fibre q x)) :
    numbered (dropNumbering r q x ν)
        (compAt (dropMor r) q x G) =
      (DiscConfiguration.drop s).precomp (numbered (firstNumbering r q x hx ν) (G x)) :=
  Emb.ext' fun i z => (compAt_apply _ q x G _ rfl (ν i).2 z).trans
    (congrArg (fun w => (G x).1 (_, w)) (toDisc.apply_symm_apply _))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem dropLabel_eq (hx : q 0 = some x) (ν : Fin s ≃ {j : Fin r // q j.succ = some x})
    (X : Fin r → A) :
    (DiscTuple.addUnit A s).obj
        ((fun i : Fibre (fun i => ((dropMor r).index i).bind q) x => X i.1) ∘
          dropNumbering r q x ν) =
      (fun j : Fibre q x => (DiscTuple.addUnit A r).obj X j.1) ∘ firstNumbering r q x hx ν :=
  funext (Fin.cases rfl fun _ => rfl)

/-- Away from the target of the forgotten disc the sources correspond. -/
def dropEquiv (hx : ¬q 0 = some x) :
    Fibre (fun i => ((dropMor r).index i).bind q) x ≃ Fibre q x :=
  Equiv.ofBijective (fun i => ⟨i.1.succ, i.2⟩)
    ⟨fun i j h => Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)), by
      rintro ⟨j, hj⟩
      induction j using Fin.cases with
      | zero => exact absurd hj hx
      | succ j => exact ⟨⟨j, hj⟩, rfl⟩⟩

theorem compAt_drop_of_ne (hx : ¬q 0 = some x) (G : ∀ x, Emb (Fibre q x)) :
    compAt (dropMor r) q x G =
      Emb.select (dropEquiv r q x hx) (dropEquiv r q x hx).injective (G x) :=
  Emb.ext' fun i z => (compAt_apply _ q x G i rfl i.2 z).trans
    (congrArg (fun w => (G x).1 (⟨i.1.succ, i.2⟩, w)) ((toDisc.apply_symm_apply _).trans
      (Subtype.ext (show ((0 : ℂ) + 1 * (z : ℂ)) = z by ring))))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem dropLabel_eq_of_ne (hx : ¬q 0 = some x) (X : Fin r → A) :
    (fun i : Fibre (fun i => ((dropMor r).index i).bind q) x => X i.1) =
      (fun j : Fibre q x => (DiscTuple.addUnit A r).obj X j.1) ∘ dropEquiv r q x hx :=
  rfl

/-- Forgetting the first disc before a morphism, in one target. -/
def dropCell (G : ∀ x, Emb (Fibre q x)) (X : Fin r → A) :
    valueObj σ (compAt (dropMor r) q x G) (fun i => X i.1) ≅
      valueObj σ (G x) (fun j : Fibre q x => (DiscTuple.addUnit A r).obj X j.1) :=
  if hx : q 0 = some x then
    opAt σ (unitOp σ _).op (dropNumbering r q x (numbering _))
      (firstNumbering r q x hx (numbering _)) (compAt_drop r q x hx (numbering _) G)
      (dropLabel_eq r q x hx (numbering _) X)
  else
    reindex σ (dropEquiv r q x hx) (compAt_drop_of_ne r q x hx G) (dropLabel_eq_of_ne r q x hx X)

/-- In the target of the forgotten disc it is the unit, at any numbering of the others. -/
theorem dropCell_pos (hx : q 0 = some x) (ν : Fin s ≃ {j : Fin r // q j.succ = some x})
    (G : ∀ x, Emb (Fibre q x)) (X : Fin r → A) :
    dropCell σ r q x G X = opAt σ (unitOp σ s).op (dropNumbering r q x ν)
      (firstNumbering r q x hx ν) (compAt_drop r q x hx ν G) (dropLabel_eq r q x hx ν X) := by
  obtain ⟨τ, rfl⟩ : ∃ τ : Fin s ≃ Fin (Nat.card {j : Fin r // q j.succ = some x}),
      ν = τ.trans (numbering _) :=
    ⟨ν.trans (numbering _).symm, Equiv.ext fun i => by simp⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨τ⟩
  exact (dif_pos hx).trans ((opAt_congr σ _ rfl (consEquiv_trans _ hx τ _) _ _).trans
    (opAt_slide σ _ (σ.unitOperation_slides τ) _ _ _ _ _ _)).symm

/-- Elsewhere it is the renumbering. -/
theorem dropCell_neg (hx : ¬q 0 = some x) (G : ∀ x, Emb (Fibre q x)) (X : Fin r → A) :
    dropCell σ r q x G X = reindex σ (dropEquiv r q x hx) (compAt_drop_of_ne r q x hx G)
      (dropLabel_eq_of_ne r q x hx X) :=
  dif_neg hx

omit q x in
/-- Forgetting the first disc before morphisms. -/
def dropIso :
    FundamentalGroupoid.map (Mor.preMap (dropMor r)) ⋙ Val σ r n ≅
      Val σ (r + 1) n ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r) :=
  precompIso σ _ _ (fun q G x X => dropCell σ r q x G X)
    (fun q G x X Y f => by
      by_cases hx : q 0 = some x
      · rw [dropCell_pos σ r q x hx (numbering _) G, dropCell_pos σ r q x hx (numbering _) G]
        exact opAt_natural σ _ _ _ _ _ _ _ _
          (pi_square _ _ _ _ (Fin.cases HEq.rfl fun _ => HEq.rfl))
      · rw [dropCell_neg σ r q x hx G, dropCell_neg σ r q x hx G]
        refine reindex_natural_of_eq σ _ _ _ _ _ _ fun i => ?_
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun q _ _ P x X => by
      by_cases hx : q 0 = some x
      · rw [dropCell_pos σ r q x hx (numbering _), dropCell_pos σ r q x hx (numbering _)]
        exact opAt_transport σ _ _ _ (P.map (continuous_apply x))
          (P.map (compAt (dropMor r) q x).continuous)
          (fun t => compAt_drop r q x hx (numbering _) (P t)) _ _ _
      · rw [dropCell_neg σ r q x hx, dropCell_neg σ r q x hx]
        exact reindex_transport σ _ (P.map (continuous_apply x))
          (P.map (compAt (dropMor r) q x).continuous)
          (fun t => compAt_drop_of_ne r q x hx (P t)) _ _ _)

/-- Forgetting before a morphism, at its coordinates. -/
theorem dropIso_hom_app (G : ∀ x, Emb (Fibre q x)) (X : Fin r → A) :
    ((dropIso σ r).hom.app ⟨⟨q, G⟩⟩).app X x = (dropCell σ r q x G X).hom :=
  rfl

end Drop

section Identity

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  [BalancedBraided B] [Preadditive B] [Linear k B] (σ : DiscCocone k B B orientation)

/-- The only source kept in a target by the identity. -/
def idNumbering (j : Fin n) : Fin 1 ≃ Fibre (some : Fin n → Option (Fin n)) j where
  toFun _ := ⟨j, rfl⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv i := Subtype.ext (Option.some_injective _ i.2).symm

/-- The discs of the identity in one target. -/
def idDiscs (j : Fin n) : Emb (Fibre (some : Fin n → Option (Fin n)) j) :=
  (Mor.id n).2 j

omit [BraidedCategory B] [BalancedBraided B] [Preadditive B] in
theorem idLabel_eq (X : Fin n → B) (j : Fin n) :
    (fun i : Fibre (some : Fin n → Option (Fin n)) j => X i.1) ∘ idNumbering j =
      (DiscTuple.update (fun _ => 𝟙_ B) 0).obj (X j) :=
  funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact (Function.update_self (0 : Fin 1) (X j) (fun _ => 𝟙_ B)).symm

/-- The value at the identity in one target, from the value at one disc. -/
def idCell (ψ : ∀ e, σ.oneDisc e ≅ 𝟭 B) (X : Fin n → B) (j : Fin n) :
    valueObj σ (idDiscs j) (fun i : Fibre (some : Fin n → Option (Fin n)) j => X i.1) ≅ X j :=
  (atNumbering σ (idNumbering j) (idDiscs j) _).symm ≪≫
    σ.value.cast rfl (idLabel_eq X j) ≪≫ (ψ (numbered (idNumbering j) (idDiscs j))).app (X j)

/-- The value at the identity. -/
def idIso (ψ : ∀ e, σ.oneDisc e ≅ 𝟭 B) : (Val σ n n).obj ⟨Mor.id n⟩ ≅ 𝟭 (Fin n → B) :=
  NatIso.ofComponents (fun X => Pi.isoMk fun j => idCell σ ψ X j) fun {X Y} f => by
    funext j
    let e := numbered (idNumbering j) (idDiscs j)
    have ha := atNumbering_natural σ (idNumbering j) (idDiscs j)
      (X := fun i : Fibre (some : Fin n → Option (Fin n)) j => X i.1) (Y := fun i => Y i.1)
      (fun i => f i.1)
    have hc : ∀ {X₀ Y₀ X₁ Y₁ : Fin 1 → B} (hX : X₀ = X₁) (hY : Y₀ = Y₁) (g : X₀ ⟶ Y₀)
        (g' : X₁ ⟶ Y₁), g ≫ eqToHom hY = eqToHom hX ≫ g' →
        ((σ.value 1).obj ⟨e⟩).map g ≫ (σ.value.cast rfl hY).hom =
          (σ.value.cast rfl hX).hom ≫ ((σ.value 1).obj ⟨e⟩).map g' := by
      intro X₀ Y₀ X₁ Y₁ hX hY g g' h
      subst hX hY
      obtain rfl : g = g' := by simpa using h
      simp [DiscValue.cast]
    have hb := hc (idLabel_eq X j) (idLabel_eq Y j) (fun i => f (idNumbering j i).1)
      ((DiscTuple.update (fun _ : Fin 1 => 𝟙_ B) 0).map (f j)) (funext fun i => by
        obtain rfl := Subsingleton.elim i 0
        have hpi : ∀ {X₀ X₁ : Fin 1 → B} (h : X₀ = X₁),
            (eqToHom h : X₀ ⟶ X₁) 0 = eqToHom (congrFun h 0) := fun h => by subst h; rfl
        simp [DiscTuple.update, idNumbering]
        erw [hpi, hpi]
        simp)
    have hd := (ψ e).hom.naturality (f j)
    show ((value σ _).obj ⟨idDiscs j⟩).map (fun i => f i.1) ≫ (idCell σ ψ Y j).hom =
      (idCell σ ψ X j).hom ≫ f j
    have key : ∀ {Z Z' W W' V V' : B} (g₀ : Z ⟶ Z') (aX : W ≅ Z) (aY : W' ≅ Z') (gs : W ⟶ W')
        (cX : W ⟶ V) (cY : W' ⟶ V') (gd : V ⟶ V') {S S' : B} (pX : V ⟶ S) (pY : V' ⟶ S')
        (g₁ : S ⟶ S'), gs ≫ aY.hom = aX.hom ≫ g₀ → gs ≫ cY = cX ≫ gd → gd ≫ pY = pX ≫ g₁ →
          g₀ ≫ aY.inv ≫ cY ≫ pY = (aX.inv ≫ cX ≫ pX) ≫ g₁ := by
      intro Z Z' W W' V V' g₀ aX aY gs cX cY gd S S' pX pY g₁ h₁ h₂ h₃
      rw [show g₀ = aX.inv ≫ gs ≫ aY.hom by rw [h₁, Iso.inv_hom_id_assoc]]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% h₂, h₃]
    exact key _ _ _ _ _ _ _ _ _ _ ha hb hd

/-- The value at the identity, at its coordinates. -/
theorem idIso_hom_app (ψ : ∀ e, σ.oneDisc e ≅ 𝟭 B) (X : Fin n → B) (j : Fin n) :
    (idIso σ ψ).hom.app X j = (idCell σ ψ X j).hom :=
  rfl

end Identity

end FactorizationHomology.Bridge.HalfPlane

end
