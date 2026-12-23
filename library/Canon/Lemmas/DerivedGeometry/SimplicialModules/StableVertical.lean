import Canon.Lemmas.DerivedGeometry.SimplicialModules.Segal
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TransportPair
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TransportSingle
import Canon.Lemmas.InfinityCat.FinPtdMerge
import Canon.Lemmas.InfinityCat.RelativeLocalization.TransportsAlong

/-!
# Modules over simplicial algebras form a coCartesian family

Transport along a map of simplicial algebras and a pointed map keeps the total quasi-isomorphisms
over identities.  A pointed map is composed of maps with at most two preimages over each position,
and at such positions the transported map is a base change or a tensor product of semifree
modules.  So the modules over simplicial commutative algebras form a coCartesian family of
symmetric monoidal infinity-categories.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isStableVertical_verticalQuasiIso`.
* `DerivedGeometry.isCoCartesianFamily_simplicialModuleFamilyProj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry.Koszul
  InfinityCat.RelativeLocalization SimplicialDifferential

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- In a square of pointed maps with an invertible map before, the preimages correspond. -/
theorem ModuleTuple.mem_fibre_square_iff {n n' m m' : FinPtd.{u}} {φ : n ⟶ m} {φ' : n' ⟶ m'}
    {w : n ⟶ n'} {w' : m ⟶ m'} [IsIso w] (h : φ ≫ w' = w ≫ φ') {j : Fin m.card}
    {j' : Fin m'.card} (hj : fibre w' j' = {j}) {c' : Fin n'.card} :
    c' ∈ fibre φ' j' ↔ ∃ c ∈ fibre φ j, w c = some c' := by
  have hj₀ : w' j = some j' := mem_fibre.1 (hj.symm ▸ Finset.mem_singleton_self j)
  have e : ∀ c, (φ c).bind w' = (w c).bind φ' := congrFun h
  constructor
  · intro hc'
    obtain ⟨c, hc⟩ := ModuleTuple.exists_fibre_eq_singleton w c'
    have hw : w c = some c' := mem_fibre.1 (hc.symm ▸ Finset.mem_singleton_self c)
    have h₁ := e c
    rw [hw, Option.bind_some, mem_fibre.1 hc'] at h₁
    obtain ⟨i, hi, hi'⟩ := Option.bind_eq_some_iff.1 h₁
    obtain rfl : i = j := Finset.mem_singleton.1 (hj ▸ mem_fibre.2 hi')
    exact ⟨c, mem_fibre.2 hi, hw⟩
  · rintro ⟨c, hc, hw⟩
    have h₁ := e c
    rw [hw, Option.bind_some, mem_fibre.1 hc, Option.bind_some, hj₀] at h₁
    exact mem_fibre.2 h₁.symm

namespace SimplicialModuleTuple

variable {X Y : SimplicialModuleTuple k}

/-- A map over an identity has bijective maps of rings. -/
theorem ringMap_bijective_of_isIso {h : X ⟶ Y} [IsIso ((toSimplicialAlgebra k).map h)]
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((ringMap h).app n) :=
  ConcreteCategory.bijective_of_isIso _

/-- A map over an identity keeps the positions in their order. -/
theorem indexHom_eq_of_isHomLift (w : X ⟶ Y) [(base k).IsHomLift (𝟙 ((base k).obj X)) w] :
    ∃ h : (X.obj.obj (op ⦋0⦌)).index.card = (Y.obj.obj (op ⦋0⦌)).index.card,
      ∀ a, (w.hom.app (op ⦋0⦌)).indexHom a = some (Fin.cast h a) := by
  have e : (base k).obj Y = (base k).obj X := IsHomLift.codomain_eq (base k) (𝟙 _) w
  have e' : (base k).map w = eqToHom e.symm :=
    (IsHomLift.fac' (base k) (𝟙 ((base k).obj X)) w).trans (by simp only [Category.id_comp, eqToHom_trans])
  have key : ∀ {p q : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (h : p = q)
      (i : Fin p.2.card),
      (eqToHom h : p ⟶ q).2 i = some (Fin.cast (congrArg (fun x => x.2.card) h) i) := by
    rintro p _ rfl i
    rfl
  exact ⟨congrArg (fun x => x.2.card) e.symm, fun a =>
    (congrFun (congrArg Prod.snd e') a).trans (key e.symm a)⟩

/-- A map over an identity has an invertible image. -/
theorem isIso_base_map {i : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (h : X ⟶ Y)
    [(base k).IsHomLift (𝟙 i) h] : IsIso ((base k).map h) := by
  rw [IsHomLift.fac' (base k) (𝟙 i) h]
  infer_instance

/-- Total quasi-isomorphisms over identities compose. -/
theorem verticalQuasiIso_comp {Z : SimplicialModuleTuple k} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : verticalQuasiIso k f) (hg : verticalQuasiIso k g) : verticalQuasiIso k (f ≫ g) := by
  have := hf.1
  have e : (base k).obj Y = (base k).obj X := IsHomLift.codomain_eq (base k) (𝟙 _) f
  have : (base k).IsHomLift (𝟙 ((base k).obj X)) g := e ▸ hg.1
  exact ⟨inferInstance, isTotalQuasiIso_comp hf.2 hg.2⟩

/-- Every map out of the image of a tuple has a lift that is a lift at every level. -/
theorem exists_levelwise_cocartesian (X : SimplicialModuleTuple k)
    {i i' : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (hX : (base k).obj X = i)
    (f : i ⟶ i') : ∃ (Y : SimplicialModuleTuple k) (ε : X ⟶ Y),
      (∀ n, ModuleTuple.IsLevelLift (ε.hom.app n)) ∧ (base k).IsStronglyCocartesian f ε := by
  subst hX
  obtain ⟨B, m⟩ := i'
  obtain ⟨Y, -, -, ε, hlift, hε⟩ :=
    X.exists_levelwise_lift f.1 (show (X.obj.obj (op ⦋0⦌)).index ⟶ FinPtd.of m.card from f.2)
  exact ⟨Y, ε, hε, isStronglyCocartesian_of_isHomLift (base k) f ε hlift
    (isStronglyCocartesian_of_levelwise ε hε)⟩

/-- A map over an identity has an invertible map of positions. -/
theorem isIso_indexHom_of_isHomLift (w : X ⟶ Y) [(base k).IsHomLift (𝟙 ((base k).obj X)) w] :
    IsIso (w.hom.app (op ⦋0⦌)).indexHom := by
  obtain ⟨h, hw⟩ := indexHom_eq_of_isHomLift w
  refine ⟨fun b => some (Fin.cast h.symm b), funext fun a => ?_, funext fun b => ?_⟩
  · change ((w.hom.app (op ⦋0⦌)).indexHom a).bind _ = some a
    rw [hw]
    rfl
  · change (some (Fin.cast h.symm b)).bind (w.hom.app (op ⦋0⦌)).indexHom = some b
    rw [Option.bind_some, hw]
    rfl

/-- Transport along a pair with at most two preimages over each position, and isomorphic algebras
where there are two. -/
theorem transportsAlong_of_fibre_card_le {A B : SimplicialObject (CommAlgCat.{u} k)}
    {n m : FinPtd.{u + 1}} (φ : A ⟶ B) (α : n ⟶ m) (hle : ∀ j, (fibre α j).card ≤ 2)
    (hiso : IsIso φ ∨ ∀ j, (fibre α j).card ≤ 1) :
    TransportsAlong (base k) (verticalQuasiIso k)
      (Prod.mkHom φ α) := by
  refine transportsAlong_of_lifts (fun _ _ _ hf => hf.1)
    (fun _ _ f _ hf => ⟨hf, isTotalQuasiIso_of_isIso f⟩)
    (fun _ _ _ f g hf hg => verticalQuasiIso_comp hf hg)
    (fun a a' ε => ∀ l, ModuleTuple.IsLevelLift (ε.hom.app l)) (fun a ha => ?_) ?_
  · exact exists_levelwise_cocartesian a ha _
  intro X X' Y Y' ψ ψ' w w' hψ hψ' hc _ hw' hcomm hw
  have hd : (base k).obj X = (A, n) := IsHomLift.domain_eq (base k)
    (Prod.mkHom φ α) ψ
  have hcd : (base k).obj X' = (B, m) := IsHomLift.codomain_eq (base k)
    (Prod.mkHom φ α) ψ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd
  have hwV := hw.1
  obtain ⟨hidx, hmap⟩ := indexHom_eq_of_isHomLift w
  have hwV' : (base k).IsHomLift (𝟙 ((base k).obj X')) w' := hw'
  have hwI := isIso_base_map (i := (base k).obj X) w
  have hwI' := isIso_base_map (i := (base k).obj X') w'
  have : IsIso ((toSimplicialAlgebra k).map w) :=
    (CategoryTheory.Prod.fst _ _).map_isIso ((base k).map w)
  have : IsIso ((toSimplicialAlgebra k).map w') :=
    (CategoryTheory.Prod.fst _ _).map_isIso ((base k).map w')
  have hi : IsIso (w.hom.app (op ⦋0⦌)).indexHom := hw.2.1
  have hi' : IsIso (w'.hom.app (op ⦋0⦌)).indexHom := isIso_indexHom_of_isHomLift w'
  have hψe : (base k).map ψ = (φ, α) :=
    (IsHomLift.eq_of_isHomLift (base k) _ ψ).symm
  have hφ : (toSimplicialAlgebra k).map ψ = φ := congrArg Prod.fst hψe
  obtain rfl : (ψ.hom.app (op ⦋0⦌)).indexHom = α := congrArg Prod.snd hψe
  refine ⟨hw', (isTotalQuasiIso_iff_isHomologyEquiv w').2 ⟨hi', fun j j' hj => ?_⟩⟩
  have hcomm₀ : (ψ.hom.app (op ⦋0⦌)).indexHom ≫ (w'.hom.app (op ⦋0⦌)).indexHom =
      (w.hom.app (op ⦋0⦌)).indexHom ≫ (ψ'.hom.app (op ⦋0⦌)).indexHom :=
    congrArg (fun g : X ⟶ Y' => (g.hom.app (op ⦋0⦌)).indexHom) hcomm
  have hfib : ∀ (s : Finset (Fin (X.obj.obj (op ⦋0⦌)).index.card)),
      fibre (ψ.hom.app (op ⦋0⦌)).indexHom j = s →
        fibre (ψ'.hom.app (op ⦋0⦌)).indexHom j' = s.image (Fin.cast hidx) := fun s hs => by
    ext c'
    rw [ModuleTuple.mem_fibre_square_iff hcomm₀ hj, hs, Finset.mem_image]
    exact exists_congr fun c => and_congr_right fun _ => by rw [hmap, Option.some_inj]
  have ha : ∀ a, fibre (w.hom.app (op ⦋0⦌)).indexHom (Fin.cast hidx a) = {a} := fun a =>
    fibre_eq_singleton_of_isIso w (hmap a)
  have hq : ∀ a, IsHomologyEquiv (X.totalDifferential a) (Y.totalDifferential (Fin.cast hidx a))
      (totalHomAt w (ha a)) := fun a =>
    ((isTotalQuasiIso_iff_isHomologyEquiv w).1 hw.2).2 a _ (ha a)
  have h2 : (fibre (ψ.hom.app (op ⦋0⦌)).indexHom j).card ≤ 2 := hle j
  rcases Nat.lt_or_ge (fibre (ψ.hom.app (op ⦋0⦌)).indexHom j).card 1 with h0 | h1
  · have h := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 h0)
    exact isHomologyEquiv_of_fibre_empty hψ hψ' hcomm ringMap_bijective_of_isIso hj h
      ((hfib _ h).trans (Finset.image_empty _))
  rcases Nat.lt_or_ge (fibre (ψ.hom.app (op ⦋0⦌)).indexHom j).card 2 with h1' | h2'
  · obtain ⟨a, h⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h1') h1)
    exact isHomologyEquiv_of_fibre_singleton hψ hψ' hcomm ringMap_bijective_of_isIso
      ringMap_bijective_of_isIso hj (ha a) h ((hfib _ h).trans (Finset.image_singleton _ _))
      (hq a)
  · have : IsIso φ := hiso.resolve_right fun h =>
      Nat.not_succ_le_self 1 (h2'.trans (h j))
    have : IsIso ((toSimplicialAlgebra k).map ψ) := hφ.symm ▸ this
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 (le_antisymm h2 h2')
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact isHomologyEquiv_of_fibre_pair hψ hψ' hcomm ringMap_bijective_of_isIso
        ringMap_bijective_of_isIso hj ringMap_bijective_of_isIso hlt hlt (ha a) (ha b) h
        ((hfib _ h).trans (by rw [Finset.image_insert, Finset.image_singleton])) (hq a) (hq b)
    · rw [Finset.pair_comm] at h
      exact isHomologyEquiv_of_fibre_pair hψ hψ' hcomm ringMap_bijective_of_isIso
        ringMap_bijective_of_isIso hj ringMap_bijective_of_isIso hlt hlt (ha b) (ha a) h
        ((hfib _ h).trans (by rw [Finset.image_insert, Finset.image_singleton])) (hq b) (hq a)

variable (k) in
/-- **Transport keeps the total quasi-isomorphisms over identities.** -/
theorem isStableVertical_verticalQuasiIso :
    IsStableVertical (base k) (verticalQuasiIso k) where
  vertical _ _ _ hf := hf.1
  iso _ _ f _ hf := ⟨hf, isTotalQuasiIso_of_isIso f⟩
  comp _ _ _ _ _ hf hg := verticalQuasiIso_comp hf hg
  transport := by
    suffices key : ∀ {i j : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (f : i ⟶ j),
        TransportsAlong (base k) (verticalQuasiIso k) f from
      fun _ _ _ _ _ _ f => @key _ _ f _ _ _ _
    rintro ⟨A, n⟩ ⟨B, m⟩ ⟨φ, α⟩
    dsimp only at φ α
    have hlift : ∀ {i i' : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (g : i ⟶ i')
        (a : SimplicialModuleTuple k), (base k).obj a = i →
          ∃ (b : SimplicialModuleTuple k) (ε : a ⟶ b), (base k).IsStronglyCocartesian g ε :=
      fun g a ha => by
        obtain ⟨b, ε, -, h⟩ := exists_levelwise_cocartesian a ha g
        exact ⟨b, ε, h⟩
    have hα : TransportsAlong (base k) (verticalQuasiIso k) (Prod.mkHom (𝟙 A) α) := by
      refine FinPtd.induction_merge (motive := fun n m α =>
        TransportsAlong (base k) (verticalQuasiIso k) (Prod.mkHom (𝟙 A) α))
        (fun n m α hle => transportsAlong_of_fibre_card_le _ _ hle (Or.inl inferInstance))
        (fun n l m α β hα hβ => ?_) α
      have h := TransportsAlong.comp (fun _ _ _ hf => hf.1) (hlift _) hα hβ
      rwa [show Prod.mkHom (𝟙 A) (α ≫ β) = Prod.mkHom (𝟙 A) α ≫ Prod.mkHom (𝟙 A) β
        from Prod.ext (Category.id_comp _).symm rfl]
    have hid : ∀ j : Fin m.card, (fibre (𝟙 m : m ⟶ m) j).card ≤ 1 := fun j => by
      rw [ModuleTuple.fibre_id, Finset.card_singleton]
    have hφ : TransportsAlong (base k) (verticalQuasiIso k) (Prod.mkHom φ (𝟙 m)) :=
      transportsAlong_of_fibre_card_le _ _ (fun j => (hid j).trans one_le_two) (Or.inr hid)
    have h := TransportsAlong.comp (fun _ _ _ hf => hf.1) (hlift _) hα hφ
    rwa [show ((φ, α) : ((A, n) : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) ⟶ (B, m)) =
      Prod.mkHom (𝟙 A) α ≫ Prod.mkHom φ (𝟙 m)
      from Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm]

end SimplicialModuleTuple

/-- **Modules over simplicial commutative algebras form a coCartesian family.** -/
theorem isCoCartesianFamily_simplicialModuleFamilyProj (k : Type u) [CommRing k] :
    IsCoCartesianFamily (simplicialModuleFamilyProj k) :=
  SimplicialModuleTuple.isCoCartesianFamily_of_isStableVertical k
    (SimplicialModuleTuple.isStableVertical_verticalQuasiIso k)

end DerivedGeometry
