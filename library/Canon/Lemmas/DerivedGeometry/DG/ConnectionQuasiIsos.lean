import Canon.Lemmas.DerivedGeometry.DG.ConnectionLifts
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorQuasiIso
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary

/-!
# Vertical quasi-isomorphisms of tuples of connections

The quasi-isomorphisms of tuples of semifree modules with connections contain the isomorphisms
and are closed under composition; those over an identity are kept by coCartesian transport, as
tensor products of quasi-isomorphisms of semifree modules are quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.ConnectionTuples.verticalQuasiIsos δ`.
* `DerivedGeometry.ConnectionTuples.isQuasiIso_of_transport`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}
  {X Y Z : ConnectionTuples δ}

variable (δ) in
/-- The quasi-isomorphisms of tuples of connections over an identity of positions. -/
def verticalQuasiIsos : MorphismProperty (ConnectionTuples δ) := fun X _ f =>
  (positions δ).IsHomLift (𝟙 ((positions δ).obj X)) f ∧ ModuleTuple.IsQuasiIso f.1.1

/-- A map given position by position by quasi-isomorphisms along a bijection is a
quasi-isomorphism. -/
theorem isQuasiIso_of_components (f : X ⟶ Y) (hI : IsIso f.1.1.indexHom)
    (src : Fin Y.index.card → Fin X.index.card) (hsrc : ∀ j, fibre f.1.1.indexHom j = {src j})
    (g : ∀ j, (X.obj (src j)).toSemifree.toDGModule ⟶ (Y.obj j).toSemifree.toDGModule)
    (hg : ∀ j, DGModule.quasiIsomorphisms R.obj (g j))
    (hmaps : ∀ j x, (f.1.1.maps j).toFun x = (g j).toLinearMap (x (src j)).val) :
    ModuleTuple.IsQuasiIso f.1.1 := by
  refine ⟨hI, fun a j haj n => ?_⟩
  have ha : a = src j := Finset.mem_singleton.1 (hsrc j ▸ mem_fibre.2 haj)
  subst ha
  have hsingle : ∀ (x : (X.obj (src j)).toSemifree.toDGModule.carrier)
      (hx : x ∈ (X.obj (src j)).toSemifree.toDGModule.deg n),
      (f.1.1.maps j).single (src j) n x hx = (g j).toLinearMap x := fun x hx => by
    refine (hmaps j _).trans (congrArg (g j).toLinearMap ?_)
    exact congrArg DGModule.Homog.val
      (Function.update_self (f := fun b => DGModule.zeroHomog _) (src j) ⟨n, x, hx⟩)
  obtain ⟨h₁, h₂⟩ := hg j n
  refine ⟨fun y hy => ?_, fun x hx hb => h₂ x hx ((hsingle x hx.1) ▸ hb)⟩
  obtain ⟨x, hx, hxy⟩ := h₁ y hy
  exact ⟨x, hx, (hsingle x hx.1).symm ▸ hxy⟩

/-- A quasi-isomorphism of tuples is given position by position along a bijection. -/
theorem exists_components_of_isQuasiIso (f : X ⟶ Y) (hf : ModuleTuple.IsQuasiIso f.1.1) :
    ∃ (src : Fin Y.index.card → Fin X.index.card)
      (_ : ∀ j, fibre f.1.1.indexHom j = {src j})
      (g : ∀ j, (X.obj (src j)).toSemifree.toDGModule ⟶ (Y.obj j).toSemifree.toDGModule),
      (∀ j, DGModule.quasiIsomorphisms R.obj (g j)) ∧
        ∀ j x, (f.1.1.maps j).toFun x = (g j).toLinearMap (x (src j)).val := by
  obtain ⟨src, hsrc, g, hg, he⟩ := ModuleTuple.exists_unaryHom_of_isQuasiIso
    (M := fun a => (X.obj a).toSemifree.toDGModule) (N := fun a => (Y.obj a).toSemifree.toDGModule)
    f.1.1 f.1.2 hf
  exact ⟨src, hsrc, g, hg, fun j x => congrArg
    (fun K : X.toSemifree.toModuleTuple ⟶ Y.toSemifree.toModuleTuple => (K.maps j).toFun x) he⟩

/-- A map followed by one given position by position: there is no sign. -/
theorem comp_maps_of_components (f : X ⟶ Y) (g : Y ⟶ Z)
    (src : Fin Z.index.card → Fin Y.index.card) (hsrc : ∀ j, fibre g.1.1.indexHom j = {src j})
    (G : ∀ j, (Y.obj (src j)).toSemifree.toDGModule ⟶ (Z.obj j).toSemifree.toDGModule)
    (hG : ∀ j x, (g.1.1.maps j).toFun x = (G j).toLinearMap (x (src j)).val)
    (j : Fin Z.index.card) (x : ∀ a, ((X.obj a).toSemifree.toDGModule).Homog) :
    ((f ≫ g).1.1.maps j).toFun x = (G j).toLinearMap ((f.1.1.maps (src j)).toFun x) := by
  have hg : g.1.1 = ModuleTuple.unaryHom (X := Y.toSemifree.toModuleTuple)
      (Y := Z.toSemifree.toModuleTuple) (𝟙 R) g.1.1.indexHom src hsrc
      (fun j => ModuleTuple.toRestrictId (G j)) :=
    ModuleTuple.Hom.ext g.1.2 rfl hG
  refine (congrArg (fun K : Y.toSemifree.toModuleTuple ⟶ Z.toSemifree.toModuleTuple =>
    ((f.1.1 ≫ K).maps j).toFun x) hg).trans ?_
  exact ModuleTuple.comp_unaryHom_maps (X := Y.toSemifree.toModuleTuple)
    (Y := Z.toSemifree.toModuleTuple) _ _ _ hsrc _ f.1.1 j x

/-- A composite of quasi-isomorphisms is one. -/
theorem isQuasiIso_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ModuleTuple.IsQuasiIso f.1.1)
    (hg : ModuleTuple.IsQuasiIso g.1.1) : ModuleTuple.IsQuasiIso (f ≫ g).1.1 := by
  obtain ⟨src, hsrc, F, hF, hFm⟩ := exists_components_of_isQuasiIso f hf
  obtain ⟨src', hsrc', G, hG, hGm⟩ := exists_components_of_isQuasiIso g hg
  have := hf.1
  have := hg.1
  have hI : IsIso (f ≫ g).1.1.indexHom :=
    inferInstanceAs (IsIso (f.1.1.indexHom ≫ g.1.1.indexHom))
  have hmem : ∀ j, f.1.1.indexHom (src (src' j)) = some (src' j) := fun j =>
    mem_fibre.1 (hsrc (src' j) ▸ Finset.mem_singleton_self _)
  have hfib : ∀ j, fibre (f ≫ g).1.1.indexHom j = {src (src' j)} := fun j => by
    obtain ⟨a, ha⟩ := @ModuleTuple.exists_fibre_eq_singleton _ _ (f ≫ g).1.1.indexHom hI j
    have hb : src (src' j) ∈ fibre (f ≫ g).1.1.indexHom j := by
      refine mem_fibre.2 ?_
      show (f.1.1.indexHom (src (src' j))).bind g.1.1.indexHom = some j
      exact (congrArg (fun o => o.bind g.1.1.indexHom) (hmem j)).trans
        (mem_fibre.1 (hsrc' j ▸ Finset.mem_singleton_self _))
    rw [ha] at hb ⊢
    exact congrArg _ (Finset.mem_singleton.1 hb).symm
  exact isQuasiIso_of_components (f ≫ g) hI _ hfib (fun j => F (src' j) ≫ G j)
    (fun j => (DGModule.quasiIsomorphisms R.obj).comp_mem _ _ (hF _) (hG j)) fun j x =>
      (comp_maps_of_components f g src' hsrc' G hGm j x).trans
        (congrArg (G j).toLinearMap (hFm _ x))

/-- An isomorphism is a quasi-isomorphism. -/
theorem isQuasiIso_of_isIso (f : X ⟶ Y) [IsIso f] : ModuleTuple.IsQuasiIso f.1.1 := by
  have hI : ∀ {U V : ConnectionTuples δ} (e : U ⟶ V) [IsIso e], IsIso e.1.1.indexHom :=
    fun {U V} e _ => ⟨(inv e).1.1.indexHom,
      congrArg (fun K : U ⟶ U => K.1.1.indexHom) (IsIso.hom_inv_id e),
      congrArg (fun K : V ⟶ V => K.1.1.indexHom) (IsIso.inv_hom_id e)⟩
  have hex : ∀ {U V : ConnectionTuples δ} (e : U ⟶ V) [IsIso e] (b : Fin V.index.card),
      ∃ (a : Fin U.index.card) (_ : fibre e.1.1.indexHom b = {a})
        (g : (U.obj a).toSemifree.toDGModule ⟶ (V.obj b).toSemifree.toDGModule),
          ∀ x : ∀ c, ((U.obj c).toSemifree.toDGModule).Homog,
            (e.1.1.maps b).toFun x = g.toLinearMap (x a).val := by
    intro U V e he b
    obtain ⟨a, ha⟩ := @ModuleTuple.exists_fibre_eq_singleton _ _ e.1.1.indexHom (hI e) b
    obtain ⟨α, m, hm, h⟩ := exists_eq_homMk e
    have ha' : fibre α b = {a} := by rw [h] at ha; exact ha
    obtain ⟨g, hg⟩ := MultilinearMap.exists_hom_eq (A := R.obj) (m b) ha'
    exact ⟨a, ha, g, fun x =>
      (congrArg (fun K : U ⟶ V => (K.1.1.maps b).toFun x) h).trans (hg x)⟩
  choose src hsrc g hg using hex f
  choose src' hsrc' g' hg' using hex (inv f)
  refine isQuasiIso_of_components f (hI f) src hsrc g (fun j => ?_) hg
  have hsrc'_src : src' (src j) = j := by
    have h₁ : f.1.1.indexHom (src j) = some j :=
      mem_fibre.1 (hsrc j ▸ Finset.mem_singleton_self _)
    have h₂ : (inv f).1.1.indexHom (src' (src j)) = some (src j) :=
      mem_fibre.1 (hsrc' (src j) ▸ Finset.mem_singleton_self _)
    have h₃ : ((inv f).1.1.indexHom (src' (src j))).bind f.1.1.indexHom = some (src' (src j)) :=
      congrFun (congrArg (fun K : Y ⟶ Y => K.1.1.indexHom) (IsIso.inv_hom_id f)) _
    exact Option.some_injective _ (h₃.symm.trans
      ((congrArg (fun o => o.bind f.1.1.indexHom) h₂).trans h₁))
  have hright : ∀ x : ∀ c, ((X.obj c).toSemifree.toDGModule).Homog,
      (g' (src j)).toLinearMap ((g (src' (src j))).toLinearMap
        (x (src (src' (src j)))).val) = (x (src j)).val := fun x => by
    have h := congrArg (fun K : X ⟶ X => (K.1.1.maps (src j)).toFun x) (IsIso.hom_inv_id f)
    rw [← hg]
    exact (comp_maps_of_components f (inv f) src' hsrc' g' hg' (src j) x).symm.trans h
  have hleft : ∀ x : ∀ c, ((Y.obj c).toSemifree.toDGModule).Homog,
      (g j).toLinearMap ((g' (src j)).toLinearMap (x (src' (src j))).val) = (x j).val := fun x => by
    have h := congrArg (fun K : Y ⟶ Y => (K.1.1.maps j).toFun x) (IsIso.inv_hom_id f)
    rw [← hg']
    exact (comp_maps_of_components (inv f) f src hsrc g hg j x).symm.trans h
  have key : ∀ (b : Fin Y.index.card) (_ : b = j)
      (G : (Y.obj b).toSemifree.toDGModule ⟶ (X.obj (src j)).toSemifree.toDGModule),
      (∀ x : ∀ c, ((X.obj c).toSemifree.toDGModule).Homog,
        G.toLinearMap ((g b).toLinearMap (x (src b)).val) = (x (src j)).val) →
      (∀ x : ∀ c, ((Y.obj c).toSemifree.toDGModule).Homog,
        (g j).toLinearMap (G.toLinearMap (x b).val) = (x j).val) →
      ∃ g₁ : (Y.obj j).toSemifree.toDGModule ⟶ (X.obj (src j)).toSemifree.toDGModule,
        (∀ n u, u ∈ (X.obj (src j)).toSemifree.toDGModule.deg n →
          g₁.toLinearMap ((g j).toLinearMap u) = u) ∧
        ∀ n y, y ∈ (Y.obj j).toSemifree.toDGModule.deg n →
          (g j).toLinearMap (g₁.toLinearMap y) = y := by
    rintro b rfl G h₁ h₂
    refine ⟨G, fun n u hu => ?_, fun n y hy => ?_⟩
    · simpa using h₁ (DGModule.slot (fun a => DGModule.zeroHomog _) (src b) ⟨n, u, hu⟩)
    · simpa using h₂ (DGModule.slot (fun a => DGModule.zeroHomog _) b ⟨n, y, hy⟩)
  obtain ⟨g₁, e₁, e₂⟩ := key _ hsrc'_src (g' (src j)) hright hleft
  have hbij : ∀ u, g₁.toLinearMap ((g j).toLinearMap u) = u := fun u => by
    induction u using DGModule.induction_on with
    | h₀ => simp
    | hadd y z hy hz => rw [map_add, map_add, hy, hz]
    | hmem n y hy => exact e₁ n y hy
  refine DGModule.quasiIsomorphisms_of_bijective ⟨Function.LeftInverse.injective hbij, fun y => ?_⟩
    fun n y hy => ⟨_, g₁.map_mem hy, e₂ n y hy⟩
  refine ⟨g₁.toLinearMap y, ?_⟩
  induction y using DGModule.induction_on with
  | h₀ => simp
  | hadd y z hy hz => rw [map_add, map_add, hy, hz]
  | hmem n y hy => exact e₂ n y hy

/-- CoCartesian transport keeps the vertical quasi-isomorphisms. -/
theorem isQuasiIso_of_transport {A A' B B' : ConnectionTuples δ} {i j : FinPtd.{u + 1}}
    (f : i ⟶ j) (φ : A ⟶ A') (φ' : B ⟶ B') (w : A ⟶ B) (w' : A' ⟶ B')
    (hφ : (positions δ).IsStronglyCocartesian f φ) (hφ' : (positions δ).IsStronglyCocartesian f φ')
    (hw' : (positions δ).IsHomLift (𝟙 j) w') (hcomm : φ ≫ w' = w ≫ φ')
    (hwv : (positions δ).IsHomLift (𝟙 i) w) (hw : ModuleTuple.IsQuasiIso w.1.1) :
    ModuleTuple.IsQuasiIso w'.1.1 := by
  obtain ⟨n, M⟩ := A
  obtain ⟨m, N⟩ := B
  obtain ⟨n⟩ := n
  obtain ⟨m⟩ := m
  have hi : FinPtd.of.{u + 1} n = i := IsHomLift.domain_eq (positions δ) (𝟙 i) w
  subst hi
  have hm : FinPtd.of.{u + 1} m = FinPtd.of.{u + 1} n :=
    IsHomLift.codomain_eq (positions δ) (𝟙 (FinPtd.of.{u + 1} n)) w
  obtain rfl : m = n := congrArg FinPtd.card hm
  have hwI : w.1.1.indexHom = 𝟙 (FinPtd.of.{u} m) :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions δ) (⟨⟨m⟩, M⟩ : ConnectionTuples δ) ⟨⟨m⟩, N⟩
      (𝟙 (FinPtd.of.{u + 1} m)) w hwv).symm
  obtain ⟨q⟩ := j
  let α : FinPtd.of.{u} m ⟶ FinPtd.of.{u} q := f
  let XA : ConnectionTuples δ := ⟨⟨m⟩, M⟩
  let XB : ConnectionTuples δ := ⟨⟨m⟩, N⟩
  have hcA := isStronglyCocartesian_toTensor XA α
  have hcB := isStronglyCocartesian_toTensor XB α
  have hA : (positions δ).IsCocartesian f (toTensor XA α) :=
    @Functor.IsStronglyCocartesian.isCocartesian_of_isStronglyCocartesian _ _ _ _ _ _ _ _ _ f _ hcA
  have hB : (positions δ).IsCocartesian f (toTensor XB α) :=
    @Functor.IsStronglyCocartesian.isCocartesian_of_isStronglyCocartesian _ _ _ _ _ _ _ _ _ f _ hcB
  have hφc : (positions δ).IsCocartesian f φ :=
    @Functor.IsStronglyCocartesian.isCocartesian_of_isStronglyCocartesian _ _ _ _ _ _ _ _ _ f _ hφ
  have hφc' : (positions δ).IsCocartesian f φ' :=
    @Functor.IsStronglyCocartesian.isCocartesian_of_isStronglyCocartesian _ _ _ _ _ _ _ _ _ f _ hφ'
  have : (positions δ).IsHomLift f φ := hφc.toIsHomLift
  have : (positions δ).IsHomLift f (toTensor XB α) := hB.toIsHomLift
  let eA : tensorTuple XA α ⟶ A' := Functor.IsCocartesian.map (positions δ) f (toTensor XA α) φ
  let eB : B' ⟶ tensorTuple XB α := Functor.IsCocartesian.map (positions δ) f φ' (toTensor XB α)
  have heA : toTensor XA α ≫ eA = φ :=
    Functor.IsCocartesian.fac (positions δ) f (toTensor XA α) φ
  have heB : φ' ≫ eB = toTensor XB α :=
    Functor.IsCocartesian.fac (positions δ) f φ' (toTensor XB α)
  have hliftA : (positions δ).IsHomLift (𝟙 (FinPtd.of.{u + 1} q)) eA :=
    Functor.IsCocartesian.map_isHomLift (positions δ) f (toTensor XA α) φ
  have hliftB : (positions δ).IsHomLift (𝟙 (FinPtd.of.{u + 1} q)) eB :=
    Functor.IsCocartesian.map_isHomLift (positions δ) f φ' (toTensor XB α)
  have hisoA : IsIso eA := inferInstanceAs
    (IsIso (Functor.IsCocartesian.codomainUniqueUpToIso (positions δ) f (toTensor XA α) φ).hom)
  have hisoB : IsIso eB := inferInstanceAs
    (IsIso (Functor.IsCocartesian.codomainUniqueUpToIso (positions δ) f φ' (toTensor XB α)).hom)
  let v : tensorTuple XA α ⟶ tensorTuple XB α := eA ≫ w' ≫ eB
  have hv : toTensor XA α ≫ v = w ≫ toTensor XB α := by
    simp only [v]
    rw [← Category.assoc, heA, ← Category.assoc, hcomm, Category.assoc, heB]
  suffices hq : ModuleTuple.IsQuasiIso v.1.1 by
    have e : w' = inv eA ≫ v ≫ inv eB := by simp [v]
    rw [e]
    exact isQuasiIso_comp (isQuasiIso_of_isIso _) (isQuasiIso_comp hq (isQuasiIso_of_isIso _))
  have hvlift : (positions δ).IsHomLift (𝟙 (FinPtd.of.{u + 1} q)) v := by
    have := hliftA
    have := hliftB
    have : (positions δ).IsHomLift (𝟙 _ ≫ 𝟙 (FinPtd.of.{u + 1} q) ≫ 𝟙 _) v := inferInstance
    simpa using this
  have hvI : v.1.1.indexHom = 𝟙 (FinPtd.of.{u} q) :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions δ) (tensorTuple XA α) (tensorTuple XB α)
      (𝟙 (FinPtd.of.{u + 1} q)) v hvlift).symm
  obtain ⟨src, hsrc, g, hg, hgm⟩ := exists_components_of_isQuasiIso (X := XA) (Y := XB) w hw
  have hsrc_id : ∀ b, src b = b := fun b => by
    have h₁ : w.1.1.indexHom (src b) = some b :=
      mem_fibre.1 (hsrc b ▸ Finset.mem_singleton_self _)
    exact Option.some_injective _ ((congrFun hwI (src b)).symm.trans h₁)
  obtain rfl : src = id := funext hsrc_id
  have hI : IsIso v.1.1.indexHom := by
    rw [hvI]
    exact inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u} q)))
  have hfib : ∀ l, fibre v.1.1.indexHom l = {id l} := fun l => by
    rw [hvI]
    exact ModuleTuple.fibre_id l
  have hexv : ∀ l, ∃ G : ((tensorTuple XA α).obj l).toSemifree.toDGModule ⟶
      ((tensorTuple XB α).obj l).toSemifree.toDGModule,
        ∀ x, (v.1.1.maps l).toFun x = G.toLinearMap (x l).val := fun l => by
    obtain ⟨γ, m', hm', e⟩ := exists_eq_homMk v
    obtain ⟨G, hG⟩ := MultilinearMap.exists_hom_eq (A := R.obj) (m' l)
      (by rw [e] at hfib; exact hfib l)
    exact ⟨G, fun x => (congrArg (fun K : tensorTuple XA α ⟶ tensorTuple XB α =>
      (K.1.1.maps l).toFun x) e).trans (hG x)⟩
  choose G hG using hexv
  refine isQuasiIso_of_components v hI id hfib G (fun l => ?_) hG
  refine quasiIsomorphisms_semifreeTensor (M := fun a => (M a).toSemifree)
    (N := fun a => (N a).toSemifree) g (fun a _ => hg a) (G l) fun x => ?_
  refine ((comp_maps_of_components (toTensor XA α) v id hfib G hG l x).symm.trans
    (congrArg (fun K : XA ⟶ tensorTuple XB α => (K.1.1.maps l).toFun x) hv)).trans ?_
  refine (comp_maps w (toTensor XB α) l x).trans ?_
  show ((crossing w.1.1.indexHom _ _).negOnePow : ℤ) • (connectionTensorMap N (fibre α l)).toFun _ = _
  have hid : ∀ (γ : FinPtd.of.{u} m ⟶ FinPtd.of.{u} m) (_ : γ = 𝟙 _) (S : Finset (Fin m))
      (d : Fin m → ℤ), crossing γ S d = 0 ∧ ∀ a, ∑ b ∈ fibre γ a, d b = d a := by
    rintro _ rfl S d
    refine ⟨Koszul.crossing_id_eq_zero _ _, fun a => ?_⟩
    rw [ModuleTuple.fibre_id]
    exact Finset.sum_singleton d a
  refine ((congrArg (fun z : ℤ => (z.negOnePow : ℤ) • (connectionTensorMap N (fibre α l)).toFun
    (MultilinearMap.values w.1.1.maps x)) (hid w.1.1.indexHom hwI _ _).1).trans ?_)
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  refine (connectionTensorMap N (fibre α l)).congr' fun a _ => DGModule.Homog.ext ?_ (hgm a x)
  exact (hid w.1.1.indexHom hwI ∅ fun b => (x b).degree).2 a

end DerivedGeometry.ConnectionTuples
