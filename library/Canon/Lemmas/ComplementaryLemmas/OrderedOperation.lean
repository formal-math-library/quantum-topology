import Canon.AlgebraicTopology.Operad.Colored
import Canon.Lemmas.ComplementaryLemmas.SimplicialLevel

/-!
# Operations on ordered tensor products

Let `C` be a simplicial category with a weakly compatible monoidal structure. An operation of
dimension `n` from a finite family of objects to an object is an order of the index set with an
`n`-simplex of the mapping space out of the ordered tensor product. Operations are composed by
substituting the orders, regrouping the factors and composing in the category of `n`-simplices. They
satisfy the laws of a coloured operad, and the operators of the simplicial structure are maps of
operads.
-/

universe w v u

open CategoryTheory MonoidalCategory SimplicialCategory Opposite

noncomputable section

namespace ComplementaryLemmas

open PlanarCoherence SymmetricCoherence

namespace OrderedOperation

section Regrouping

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The presentation of an ordered tensor product by its factors. -/
abbrev factorPres {ι : Type*} (X : ι → C) (l : List ι) :
    listTensor X l ≅ word (l.flatMap fun i => [X i]) :=
  listPres (fun i => objPres (X i)) l

/-- The factors of an ordered tensor product, renumbered along a bijection. -/
def reindex {I I' : Type*} (e : I ≃ I') (X : I' → C) :
    ∀ l : List I', listTensor (X ∘ e) (l.map e.symm) ≅ listTensor X l
  | [] => Iso.refl _
  | i :: l => eqToIso (congrArg X (e.apply_symm_apply i)) ⊗ᵢ reindex e X l

/-- Renumbering the factors is planar. -/
theorem isPlanar_reindex {I I' : Type*} (e : I ≃ I') {X : I' → C} {L : I' → List C}
    (x : ∀ i, X i ≅ word (L i)) (l : List I') :
    IsPlanar (listPres (fun i => x (e i)) (l.map e.symm)) (listPres x l) (reindex e X l).hom := by
  induction l with
  | nil => exact IsPlanar.id
  | cons i l ih =>
    have h {i i' : I'} (h : i = i') : IsPlanar (x i) (x i') (eqToIso (congrArg X h)).hom := by
      subst h
      exact IsPlanar.id
    exact (h (e.apply_symm_apply i)).tensor ih

/-- The factors `X j i` of a family of families can first be multiplied over `i` and then over
`j`. -/
def regroupSigma {J : Type*} {I : J → Type*} (X : ∀ j, I j → C) (L : ∀ j, List (I j))
    (m : List J) : listTensor (fun p : Σ j, I j => X p.1 p.2) (m.flatMap fun j =>
      (L j).map (Sigma.mk j)) ⟶ listTensor (fun j => listTensor (X j) (L j)) m :=
  (PlanarCoherence.regroup _ _ m).hom ≫
    listTensorMap (fun j => (mapIso (fun p : Σ j, I j => X p.1 p.2) (Sigma.mk j) (L j)).hom) m

/-- Regrouping a family of families of presented objects is planar. -/
theorem isPlanar_regroupSigma' {J : Type*} {I : J → Type*} {X : ∀ j, I j → C}
    {M : ∀ j, I j → List C} (x : ∀ j i, X j i ≅ word (M j i)) (L : ∀ j, List (I j)) (m : List J) :
    IsPlanar (listPres (fun p : Σ j, I j => x p.1 p.2) _)
      (listPres (fun j => listPres (x j) (L j)) m) (regroupSigma X L m) :=
  (isPlanar_regroup _ _ m).comp (isPlanar_listTensorMap _ (fun j => isPlanar_mapIso
    (fun p : Σ j, I j => x p.1 p.2) (Sigma.mk j) (L j)) m)

/-- Regrouping a family of families is planar. -/
theorem isPlanar_regroupSigma {J : Type*} {I : J → Type*} (X : ∀ j, I j → C)
    (L : ∀ j, List (I j)) (m : List J) :
    IsPlanar (factorPres _ _) (listPres (fun j => factorPres (X j) (L j)) m)
      (regroupSigma X L m) :=
  isPlanar_regroupSigma' (fun j i => objPres (X j i)) L m

end Regrouping

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [MonoidalCategory C]
  {h : WeaklyCompatibleMonoidal C} {n : SimplexCategoryᵒᵖ}

open LevelCat

/-- Renumbering the factors is natural for simplices. -/
theorem listMap_reindex {I I' : Type*} (e : I ≃ I') {X Y : I' → C}
    (φ : ∀ i, (of (X i) : LevelCat h n) ⟶ of (Y i)) (l : List I') :
    listMap (X := X ∘ e) (Y := Y ∘ e) (fun i => φ (e i)) (l.map e.symm) ≫
        (ofCategory h n).map (reindex e Y l).hom =
      (ofCategory h n).map (reindex e X l).hom ≫ listMap φ l := by
  induction l with
  | nil => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | cons i l ih =>
    have h' {i i' : I'} (h' : i = i') : φ i ≫ (ofCategory h n).map (eqToHom (congrArg Y h')) =
        (ofCategory h n).map (eqToHom (congrArg X h')) ≫ φ i' := by
      subst h'
      exact ((congrArg (_ ≫ ·) ((ofCategory h n).map_id _)).trans (Category.comp_id _)).trans
        ((congrArg (· ≫ _) ((ofCategory h n).map_id _)).trans (Category.id_comp _)).symm
    have e' {A A' B B' D D' E E' : LevelCat h n} {f : A ⟶ A'} {g : B ⟶ B'} {p : A' ⟶ D'}
        {q : B' ⟶ E'} {p' : A ⟶ D} {q' : B ⟶ E} {f' : D ⟶ D'} {g' : E ⟶ E'}
        (h₁ : f ≫ p = p' ≫ f') (h₂ : g ≫ q = q' ≫ g') :
        (f ⊗ₘ g) ≫ (p ⊗ₘ q) = (p' ⊗ₘ q') ≫ (f' ⊗ₘ g') := by
      rw [tensorHom_comp_tensorHom, h₁, h₂, tensorHom_comp_tensorHom]
    exact (congrArg (_ ≫ ·) (ofCategory_map_tensorHom _ _)).trans
      ((e' (h' (e.apply_symm_apply i)) ih).trans
        (congrArg (· ≫ _) (ofCategory_map_tensorHom _ _).symm))

/-- Regrouping a family of families is natural for simplices. -/
theorem listMap_regroupSigma {J : Type*} {I : J → Type*} {X Y : ∀ j, I j → C}
    (φ : ∀ j i, (of (X j i) : LevelCat h n) ⟶ of (Y j i)) (L : ∀ j, List (I j)) (m : List J) :
    listMap (X := fun p : Σ j, I j => X p.1 p.2) (Y := fun p : Σ j, I j => Y p.1 p.2)
        (fun p => φ p.1 p.2) (m.flatMap fun j => (L j).map (Sigma.mk j)) ≫
        (ofCategory h n).map (regroupSigma Y L m) =
      (ofCategory h n).map (regroupSigma X L m) ≫ listMap (fun j => listMap (φ j) (L j)) m := by
  have h' {A A' B B' D D' : LevelCat h n} {f : A ⟶ A'} {r' : A' ⟶ B'} {r : A ⟶ B} {g : B ⟶ B'}
      {s' : B' ⟶ D'} {s : B ⟶ D} {k : D ⟶ D'} (h₁ : f ≫ r' = r ≫ g) (h₂ : g ≫ s' = s ≫ k) :
      f ≫ r' ≫ s' = (r ≫ s) ≫ k := by
    rw [reassoc_of% h₁, h₂, Category.assoc]
  have e (X : ∀ j, I j → C) : (ofCategory h n).map (regroupSigma X L m) =
      (ofCategory h n).map (PlanarCoherence.regroup (fun p : Σ j, I j => X p.1 p.2)
        (fun j => (L j).map (Sigma.mk j)) m).hom ≫ listMap (fun j => (ofCategory h n).map
          (mapIso (fun p : Σ j, I j => X p.1 p.2) (Sigma.mk j) (L j)).hom) m :=
    ((ofCategory h n).map_comp _ _).trans (congrArg (_ ≫ ·) (ofCategory_map_listTensorMap _ _))
  refine (congrArg (_ ≫ ·) (e Y)).trans ((h' (listMap_regroup _ _ m) ?_).trans
    (congrArg (· ≫ _) (e X).symm))
  exact (listMap_comp _ _ m).symm.trans ((congrArg (fun ψ => listMap ψ m) (funext fun j =>
    listMap_mapIso (fun p : Σ j, I j => φ p.1 p.2) (Sigma.mk j) (L j))).trans (listMap_comp _ _ m))

variable (h n) in
/-- An operation of dimension `n` from a family `X` of objects to `Y`: an order of the indices with
an `n`-simplex of the mapping space from the ordered tensor product of the `X i` to `Y`. -/
abbrev _root_.ComplementaryLemmas.OrderedOperation {I : Type} (X : I → C) (Y : C) : Type v :=
  Σ l : {l : List I // l.Nodup ∧ ∀ i, i ∈ l}, ((of (listTensor X l.1) : LevelCat h n) ⟶ of Y)

/-- Operations agree if their orders agree and their simplices agree up to the identification of
the two ordered tensor products. -/
theorem ext' {I : Type} {X : I → C} {Y : C} {φ ψ : OrderedOperation h n X Y} (hl : φ.1.1 = ψ.1.1)
    (hf : φ.2 = (ofCategory h n).map (eqToHom (congrArg (listTensor X) hl)) ≫ ψ.2) : φ = ψ := by
  obtain ⟨⟨l, hl'⟩, f⟩ := φ
  obtain ⟨⟨m, hm⟩, g⟩ := ψ
  obtain rfl : l = m := hl
  exact Sigma.ext rfl (heq_of_eq (hf.trans
    ((congrArg (· ≫ g) ((ofCategory h n).map_id _)).trans (Category.id_comp g))))

/-- Renumbering the inputs of an operation. -/
def relabel {I I' : Type} {X : I' → C} {Y : C} (e : I ≃ I') (φ : OrderedOperation h n X Y) :
    OrderedOperation h n (X ∘ e) Y :=
  ⟨⟨φ.1.1.map e.symm, φ.1.2.1.map e.symm.injective,
    fun i => List.mem_map.2 ⟨e i, φ.1.2.2 _, e.symm_apply_apply i⟩⟩,
    (ofCategory h n).map (reindex e X φ.1.1).hom ≫ φ.2⟩

variable (h n) in
/-- The identity operation of an object. -/
def unit (X : C) : OrderedOperation h n (fun _ : PUnit => X) X :=
  ⟨⟨[PUnit.unit], List.nodup_singleton _, fun _ => List.mem_singleton.2 rfl⟩,
    (ofCategory h n).map (ρ_ X).hom⟩

/-- Substituting operations into the inputs of an operation: the orders are substituted, the
factors regrouped, and the simplices multiplied and composed. -/
def comp {J : Type} {I : J → Type} {X : ∀ j, I j → C} {Y : J → C} {Z : C}
    (φ : ∀ j, OrderedOperation h n (X j) (Y j)) (ω : OrderedOperation h n Y Z) :
    OrderedOperation h n (fun p : Σ j, I j => X p.1 p.2) Z :=
  ⟨⟨ω.1.1.flatMap fun j => (φ j).1.1.map (Sigma.mk j), by
      refine List.nodup_flatMap.2 ⟨fun j _ => (φ j).1.2.1.map sigma_mk_injective,
        ω.1.2.1.imp fun hab x hx hy => ?_⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, h⟩ := List.mem_map.1 hy
      exact hab (congrArg Sigma.fst h).symm,
    fun x => List.mem_flatMap.2
      ⟨x.1, ω.1.2.2 _, List.mem_map.2 ⟨x.2, (φ x.1).1.2.2 _, rfl⟩⟩⟩,
    (ofCategory h n).map (regroupSigma X (fun j => (φ j).1.1) ω.1.1) ≫
      listMap (fun j => (φ j).2) ω.1.1 ≫ ω.2⟩

/-- The canonical isomorphisms in a composite can be compared in `C`. -/
theorem map_comp_comp {A B B' D E : C} {p : A ⟶ B} {p' : B ⟶ D} {i : A ⟶ B'} {q : B' ⟶ D}
    (e : p ≫ p' = i ≫ q) (f : (of D : LevelCat h n) ⟶ of E) :
    (ofCategory h n).map p ≫ (ofCategory h n).map p' ≫ f =
      (ofCategory h n).map i ≫ (ofCategory h n).map q ≫ f := by
  have h' {A B B' D E : LevelCat h n} {p : A ⟶ B} {p' : B ⟶ D} {i : A ⟶ B'} {q : B' ⟶ D}
      (e : p ≫ p' = i ≫ q) (f : D ⟶ E) : p ≫ p' ≫ f = i ≫ q ≫ f := by
    rw [reassoc_of% e]
  exact h' (((ofCategory h n).map_comp p p').symm.trans
    ((congrArg (ofCategory h n).map e).trans ((ofCategory h n).map_comp i q))) f

/-- The canonical isomorphisms in a composite can be compared in `C`. -/
theorem map_comp_eq {A B B' D D' : C} {p : A ⟶ B} {p' : B ⟶ D} {i : A ⟶ B'} {q : B' ⟶ D'}
    {s : D' ⟶ D} (e : p ≫ p' = i ≫ q ≫ s) : (ofCategory h n).map p ≫ (ofCategory h n).map p' =
      (ofCategory h n).map i ≫ (ofCategory h n).map q ≫ (ofCategory h n).map s := by
  rw [← Functor.map_comp, e, Functor.map_comp, Functor.map_comp]

/-- The canonical isomorphisms in a composite can be compared in `C`. -/
theorem map_comp_eq₄ {A B B' D D' E : C} {p : A ⟶ B} {p' : B ⟶ D} {i : A ⟶ B'} {q : B' ⟶ D'}
    {s : D' ⟶ E} {t : E ⟶ D} (e : p ≫ p' = i ≫ q ≫ s ≫ t) :
    (ofCategory h n).map p ≫ (ofCategory h n).map p' = (ofCategory h n).map i ≫
      (ofCategory h n).map q ≫ (ofCategory h n).map s ≫ (ofCategory h n).map t := by
  rw [← Functor.map_comp, e, Functor.map_comp, Functor.map_comp, Functor.map_comp]

theorem relabel_refl {I : Type} {X : I → C} {Y : C} (φ : OrderedOperation h n X Y) :
    relabel (Equiv.refl I) φ = φ :=
  ext' (List.map_id _) (congrArg (fun p => (ofCategory h n).map p ≫ φ.2)
    ((isPlanar_reindex (Equiv.refl I) (fun i => objPres (X i)) φ.1.1).ext
      (isPlanar_eqToHom (fun i => objPres (X i)) (List.map_id _))))

theorem relabel_trans {I I' I'' : Type} {X : I'' → C} {Y : C} (e : I ≃ I') (f : I' ≃ I'')
    (φ : OrderedOperation h n X Y) : relabel e (relabel f φ) = relabel (e.trans f) φ := by
  have hl : (φ.1.1.map f.symm).map e.symm = φ.1.1.map (e.trans f).symm := List.map_map
  let x := fun i => objPres (X i)
  exact ext' hl (map_comp_comp (((isPlanar_reindex e (fun i => x (f i)) _).comp
    (isPlanar_reindex f x φ.1.1)).ext ((isPlanar_eqToHom (fun i => x (f (e i))) hl).comp
      (isPlanar_reindex (e.trans f) x φ.1.1))) φ.2)

theorem id_comp {J : Type} {Y : J → C} {Z : C} (ω : OrderedOperation h n Y Z) :
    comp (fun j => unit h n (Y j)) ω = relabel (Equiv.sigmaPUnit J) ω := by
  have hl : (ω.1.1.flatMap fun j => [PUnit.unit].map (Sigma.mk j)) =
      ω.1.1.map (Equiv.sigmaPUnit J).symm := by
    induction ω.1.1 with
    | nil => rfl
    | cons j l ih => exact congrArg (_ :: ·) ih
  refine ext' hl ((congrArg (fun p => _ ≫ p ≫ ω.2) (ofCategory_map_listTensorMap
    (fun j => (ρ_ (Y j)).hom) ω.1.1).symm).trans (map_comp_comp ?_ ω.2))
  exact ((isPlanar_regroupSigma _ _ _).comp (isPlanar_listTensorMap
    (fun j => factorPres (fun _ : PUnit => Y j) [PUnit.unit])
    (fun j => isPlanar_rightUnitor (fun _ : PUnit => objPres (Y j)) PUnit.unit) _)).ext
    ((isPlanar_eqToHom _ hl).comp (isPlanar_reindex (Equiv.sigmaPUnit J)
      (fun j => objPres (Y j)) ω.1.1))

theorem comp_id {I : Type} {X : I → C} {Z : C} (φ : OrderedOperation h n X Z) :
    comp (fun _ : PUnit => φ) (unit h n Z) =
      relabel (⟨Sigma.snd, fun i => ⟨⟨⟩, i⟩, fun _ => rfl, fun _ => rfl⟩ :
        (Σ _ : PUnit, I) ≃ I) φ := by
  have hl : ([PUnit.unit].flatMap fun j => φ.1.1.map (Sigma.mk j)) =
      φ.1.1.map (⟨Sigma.snd, fun i => ⟨⟨⟩, i⟩, fun _ => rfl, fun _ => rfl⟩ :
        (Σ _ : PUnit, I) ≃ I).symm := List.append_nil _
  have h' {A B : LevelCat h n} (f : A ⟶ B) :
      (f ⊗ₘ 𝟙 (𝟙_ (LevelCat h n))) ≫ (ρ_ B).hom = (ρ_ A).hom ≫ f := by simp
  refine ext' hl ((congrArg (_ ≫ ·) (h' φ.2)).trans (map_comp_comp ?_ φ.2))
  exact ((isPlanar_regroupSigma (fun _ : PUnit => X) (fun _ => φ.1.1) [PUnit.unit]).comp
    (isPlanar_rightUnitor (fun _ : PUnit => factorPres X φ.1.1) PUnit.unit)).ext
    ((isPlanar_eqToHom _ hl).comp (isPlanar_reindex (⟨Sigma.snd, fun i => ⟨⟨⟩, i⟩, fun _ => rfl,
      fun _ => rfl⟩ : (Σ _ : PUnit, I) ≃ I) (fun i => objPres (X i)) φ.1.1))

theorem comp_relabel_outer {J J' : Type} {I : J → Type} {X : ∀ j, I j → C} {Y : J → C} {Z : C}
    (e : J' ≃ J) (φ : ∀ j, OrderedOperation h n (X j) (Y j)) (ω : OrderedOperation h n Y Z) :
    comp (fun j' => φ (e j')) (relabel e ω) = relabel (Equiv.sigmaCongrLeft e) (comp φ ω) := by
  have key : ∀ (j₀ : J') (j : J), e j₀ = j → (φ (e j₀)).1.1.map (Sigma.mk j₀) =
      (φ j).1.1.map ((Equiv.sigmaCongrLeft e).symm ∘ Sigma.mk j) := by
    rintro j₀ _ rfl
    exact List.map_congr_left fun i _ => ((Equiv.sigmaCongrLeft e).symm_apply_apply ⟨j₀, i⟩).symm
  have hl : ((ω.1.1.map e.symm).flatMap fun j' => (φ (e j')).1.1.map (Sigma.mk j')) =
      (ω.1.1.flatMap fun j => (φ j).1.1.map (Sigma.mk j)).map (Equiv.sigmaCongrLeft e).symm := by
    simp only [List.map_flatMap, List.flatMap_map, List.map_map]
    exact List.flatMap_congr fun j _ => key _ _ (e.apply_symm_apply j)
  have h' {A B B' D D' E E' G : LevelCat h n} {p : A ⟶ B} {f : B ⟶ D} {r : D ⟶ E} {r' : B ⟶ B'}
      {f' : B' ⟶ E} {i : A ⟶ D'} {q : D' ⟶ E'} {s : E' ⟶ B'} (h₁ : f ≫ r = r' ≫ f')
      (h₂ : p ≫ r' = i ≫ q ≫ s) (g : E ⟶ G) :
      p ≫ f ≫ r ≫ g = i ≫ q ≫ s ≫ f' ≫ g := by
    rw [reassoc_of% h₁, reassoc_of% h₂]
  refine ext' hl (h' (listMap_reindex e (fun j => (φ j).2) ω.1.1) (map_comp_eq ?_) ω.2)
  exact ((isPlanar_regroupSigma _ _ _).comp
    (isPlanar_reindex e (fun j => factorPres (X j) (φ j).1.1) _)).ext
    ((isPlanar_eqToHom _ hl).comp ((isPlanar_reindex (Equiv.sigmaCongrLeft e)
      (fun p : Σ j, I j => objPres (X p.1 p.2)) _).comp (isPlanar_regroupSigma X _ ω.1.1)))

theorem comp_relabel_inner {J : Type} {I I' : J → Type} {X : ∀ j, I j → C} {Y : J → C} {Z : C}
    (e : ∀ j, I' j ≃ I j) (φ : ∀ j, OrderedOperation h n (X j) (Y j))
    (ω : OrderedOperation h n Y Z) :
    comp (fun j => relabel (e j) (φ j)) ω = relabel (Equiv.sigmaCongrRight e) (comp φ ω) := by
  have hl : (ω.1.1.flatMap fun j => ((φ j).1.1.map (e j).symm).map (Sigma.mk j)) =
      (ω.1.1.flatMap fun j => (φ j).1.1.map (Sigma.mk j)).map (Equiv.sigmaCongrRight e).symm := by
    simp only [List.map_flatMap, List.map_map]
    rfl
  have h' {A B D E F B' D' : LevelCat h n} {p : A ⟶ B} {r : B ⟶ D} {f : D ⟶ E} {g : E ⟶ F}
      {i : A ⟶ B'} {q : B' ⟶ D'} {s : D' ⟶ D} (h₂ : p ≫ r = i ≫ q ≫ s) :
      p ≫ (r ≫ f) ≫ g = i ≫ q ≫ s ≫ f ≫ g := by
    rw [Category.assoc, reassoc_of% h₂]
  refine ext' hl ((congrArg (fun f => _ ≫ f ≫ ω.2) ((listMap_comp _ _ _).trans (congrArg (· ≫ _)
    (ofCategory_map_listTensorMap _ _).symm))).trans (h' (map_comp_eq ?_)))
  exact ((isPlanar_regroupSigma _ _ _).comp (isPlanar_listTensorMap _
    (fun j => isPlanar_reindex (e j) (fun i => objPres (X j i)) (φ j).1.1) _)).ext
    ((isPlanar_eqToHom _ hl).comp ((isPlanar_reindex (Equiv.sigmaCongrRight e)
      (fun p : Σ j, I j => objPres (X p.1 p.2)) _).comp (isPlanar_regroupSigma X _ ω.1.1)))

theorem comp_assoc {K : Type} {J : K → Type} {I : ∀ k, J k → Type} {W : ∀ k j, I k j → C}
    {X : ∀ k, J k → C} {Y : K → C} {Z : C} (φ : ∀ k j, OrderedOperation h n (W k j) (X k j))
    (χ : ∀ k, OrderedOperation h n (X k) (Y k)) (ω : OrderedOperation h n Y Z) :
    comp (fun k => comp (φ k) (χ k)) ω = relabel (Equiv.sigmaAssoc I).symm
      (comp (fun q : Σ k, J k => φ q.1 q.2) (comp χ ω)) := by
  have hl : (ω.1.1.flatMap fun k => ((χ k).1.1.flatMap fun j =>
      (φ k j).1.1.map (Sigma.mk j)).map (Sigma.mk k)) =
      ((ω.1.1.flatMap fun k => (χ k).1.1.map (Sigma.mk k)).flatMap fun q : Σ k, J k =>
        (φ q.1 q.2).1.1.map (Sigma.mk q)).map (Equiv.sigmaAssoc I).symm.symm := by
    simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map,
      Function.comp_def]
    rfl
  have h' {A B D E F G A' B' D' E' : LevelCat h n} {p : A ⟶ B} {r : B ⟶ D} {f : D ⟶ E} {g : E ⟶ F}
      {k : F ⟶ G} {i : A ⟶ A'} {q : A' ⟶ B'} {s : B' ⟶ D'} {t : D' ⟶ D} {f' : D' ⟶ E'}
      {t' : E' ⟶ E} (h₁ : f' ≫ t' = t ≫ f) (h₂ : p ≫ r = i ≫ q ≫ s ≫ t) :
      p ≫ (r ≫ f ≫ g) ≫ k = i ≫ q ≫ s ≫ f' ≫ t' ≫ g ≫ k := by
    simp only [Category.assoc]
    rw [reassoc_of% h₂, reassoc_of% h₁]
  refine ext' hl ((congrArg (fun f => _ ≫ f ≫ ω.2) ((listMap_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    (ofCategory_map_listTensorMap _ _).symm (listMap_comp _ _ _)))).trans
      (h' (listMap_regroupSigma (fun k j => (φ k j).2) _ _) (map_comp_eq₄ ?_)))
  exact ((isPlanar_regroupSigma _ _ _).comp (isPlanar_listTensorMap _
    (fun k => isPlanar_regroupSigma (W k) (fun j => (φ k j).1.1) (χ k).1.1) _)).ext
    ((isPlanar_eqToHom _ hl).comp ((isPlanar_reindex (Equiv.sigmaAssoc I).symm
      (fun p : Σ q : Σ k, J k, I q.1 q.2 => objPres (W p.1.1 p.1.2 p.2)) _).comp
        ((isPlanar_regroupSigma (fun q : Σ k, J k => W q.1 q.2) _ _).comp
          (isPlanar_regroupSigma' (fun k j => factorPres (W k j) (φ k j).1.1) _ _))))

section Operators

variable {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)

/-- An operator of the simplicial structure, on the operations of dimension `n`. -/
def map {I : Type} {X : I → C} {Y : C} (φ : OrderedOperation h n X Y) : OrderedOperation h m X Y :=
  ⟨φ.1, restrict θ φ.2⟩

theorem map_relabel {I I' : Type} {X : I' → C} {Y : C} (e : I ≃ I')
    (φ : OrderedOperation h n X Y) : map θ (relabel e φ) = relabel e (map θ φ) :=
  Sigma.ext rfl (heq_of_eq ((restrict_comp θ _ φ.2).trans
    (congrArg (· ≫ _) (restrict_ofCategory_map θ _))))

theorem map_unit (X : C) : map θ (unit h n X) = unit h m X :=
  Sigma.ext rfl (heq_of_eq (restrict_ofCategory_map θ _))

theorem map_comp {J : Type} {I : J → Type} {X : ∀ j, I j → C} {Y : J → C} {Z : C}
    (φ : ∀ j, OrderedOperation h n (X j) (Y j)) (ω : OrderedOperation h n Y Z) :
    map θ (comp φ ω) = comp (fun j => map θ (φ j)) (map θ ω) :=
  Sigma.ext rfl (heq_of_eq ((restrict_comp θ _ _).trans (congrArg₂ (· ≫ ·)
    (restrict_ofCategory_map θ _) ((restrict_comp θ _ _).trans
      (congrArg (· ≫ _) (restrict_listMap θ _ _))))))

end Operators

end OrderedOperation

end ComplementaryLemmas
