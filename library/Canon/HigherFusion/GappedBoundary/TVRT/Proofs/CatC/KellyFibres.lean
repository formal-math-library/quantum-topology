/-
Families of Kelly products over the fibres of maps of finite pointed sets are Kelly products.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.FibreProducts
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellySmall

/-!
# Kelly products of Kelly products over fibres

The products over the fibres of `r : ⟨m⟩ ⟶ ⟨k⟩` have products over the fibres of `g : ⟨k⟩ ⟶ ⟨1⟩`
again: these are the products over the fibres of `r ≫ g`.

## Main results

* `FurtherProofs.CatC.isKelly_of_pi_comp`: products of products are products.
* `FurtherProofs.CatC.FibreProducts.isEquivalence_of_isStep`: families of objects are known by
  their parts.
* `FurtherProofs.CatC.FibreProducts.exists_isKelly_of_isStep`: functors over maps to `⟨1⟩` are
  Kelly products.
* `FurtherProofs.CatC.FibreProducts.exists_equivalence`: the product of a single category.
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC

/-- Functors are isomorphic when they are so after restriction along a functor that is fully
faithful on functors of their kind. -/
private theorem nonempty_iso {C D E : Type*} [Category* C] [Category* D] [Category* E] {q : C ⥤ D}
    {P : (D ⥤ E) → Prop} (H : ∀ {T T' : D ⥤ E}, P T → P T' → ∀ η : q ⋙ T ⟶ q ⋙ T',
      ∃! θ : T ⟶ T', Functor.whiskerLeft q θ = η) {T T' : D ⥤ E} (hT : P T) (hT' : P T')
    (a : q ⋙ T ≅ q ⋙ T') : Nonempty (T ≅ T') := by
  obtain ⟨α, hα, -⟩ := H hT hT' a.hom
  obtain ⟨β, hβ, -⟩ := H hT' hT a.inv
  exact ⟨⟨α, β,
    (H hT hT (𝟙 _)).unique ((Functor.whiskerLeft_comp ..).trans (by rw [hα, hβ, a.hom_inv_id])) rfl,
    (H hT' hT' (𝟙 _)).unique
      ((Functor.whiskerLeft_comp ..).trans (by rw [hα, hβ, a.inv_hom_id])) rfl⟩⟩

section

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)] [∀ i, Preadditive (A i)]
  [∀ i, Linear ℂ (A i)] {E : Type} [SmallCategory E] [Preadditive E] [Linear ℂ E]

/-- A functor isomorphic to a Kelly product is a Kelly product. -/
theorem IsKelly.of_iso {S : Set ι} {q q' : (∀ i, A i) ⥤ E} (e : q ≅ q') (hq : IsKelly S q) :
    IsKelly S q' where
  isMultiRex := hq.isMultiRex.of_iso e
  existsUnique {X _ _ _ G G'} hG hG' η := by
    obtain ⟨θ, hθ, hu⟩ := hq.existsUnique hG hG'
      (Functor.whiskerRight e.hom G ≫ η ≫ Functor.whiskerRight e.inv G')
    refine ⟨θ, ?_, fun θ' hθ' => hu θ' ?_⟩
    · ext x
      have h := congrArg (fun α => α.app x ≫ G'.map (e.hom.app x)) hθ
      rw [← cancel_epi (G.map (e.hom.app x))]
      simpa [← Functor.map_comp] using h
    · ext x
      simp [← hθ']
  exists_extension {X _ _ _ _ T} hT := by
    obtain ⟨G, hG, ⟨a⟩⟩ := hq.exists_extension hT
    exact ⟨G, hG, ⟨Functor.isoWhiskerRight e.symm G ≪≫ a⟩⟩

variable [∀ i, HasFiniteColimits (A i)] {κ : Type} [Finite κ] {K : κ → Type}
  [∀ l, SmallCategory (K l)] [∀ l, Preadditive (K l)] [∀ l, Linear ℂ (K l)]
  [∀ l, HasFiniteColimits (K l)] {S : κ → Set ι} {q : ∀ l, (∀ i, A i) ⥤ K l}

/-- A functor of several variables is a Kelly product when it is so after restriction along Kelly
products of disjoint groups of variables. -/
theorem isKelly_of_pi_comp (hS : Pairwise fun l l' => Disjoint (S l) (S l'))
    (hq : ∀ l, IsKelly (S l) (q l)) {R : Set κ} {T : (∀ l, K l) ⥤ E} (hT : IsMultiRex R T)
    (h : IsKelly (⋃ l ∈ R, S l) (Functor.pi' q ⋙ T)) : IsKelly R T where
  isMultiRex := hT
  existsUnique {X _ _ _ G G'} hG hG' η := by
    obtain ⟨θ, hθ, hu⟩ := h.existsUnique hG hG' (Functor.whiskerLeft (Functor.pi' q) η)
    exact ⟨θ, (existsUnique_whiskerLeft_pi hS hq (hT.comp hG) (hT.comp hG') _).unique hθ rfl,
      fun θ' hθ' => hu θ' (congrArg (Functor.whiskerLeft (Functor.pi' q)) hθ')⟩
  exists_extension {X _ _ _ _ T'} hT' := by
    obtain ⟨G, hG, ⟨a⟩⟩ := h.exists_extension
      (IsMultiRex.pi_comp hS (fun l => (hq l).isMultiRex) hT')
    exact ⟨G, hG, nonempty_iso (existsUnique_whiskerLeft_pi hS hq (R := R)) (hT.comp hG) hT' a⟩

end

namespace FibreProducts

variable {m : SegalGamma} {A : Fin m → RexCat.{0, 0, 0} ℂ} {K : FibreProducts A}

/-- Families of objects have finite colimits, pointwise. -/
theorem hasFiniteColimits {k : SegalGamma} (r : m ⟶ k) : HasFiniteColimits (K.Fam r) :=
  ⟨fun _ _ _ => ⟨fun _ => pi.hasColimit_of_hasColimit_comp_eval⟩⟩

attribute [local instance] PiAbelian.preadditive linear hasFiniteColimits

/-- Families over the only point are objects of the product over its fibre. -/
private theorem exists_eval (r : m ⟶ (1 : ℕ)) :
    ∃ e : K.prod r (0 : Fin 1) ≌ K.Fam r, IsRex e.functor ∧ IsRex e.inverse ∧
      Nonempty (Pi.eval _ (0 : Fin 1) ⋙ e.functor ≅ 𝟭 (K.Fam r)) := by
  let F : K.Fam r ⥤ K.prod r (0 : Fin 1) := Pi.eval _ (0 : Fin 1)
  have : F.IsEquivalence :=
    { faithful := ⟨fun {x y f g} h => funext fun j => by
        obtain rfl := Subsingleton.elim j (0 : Fin 1)
        exact h⟩
      full := ⟨fun f => ⟨fun | (0 : Fin 1) => f, rfl⟩⟩
      essSurj := ⟨fun x => ⟨fun | (0 : Fin 1) => x, ⟨Iso.refl _⟩⟩⟩ }
  have : F.Additive := ⟨rfl⟩
  have : F.Linear ℂ := ⟨fun _ _ => rfl⟩
  exact ⟨F.asEquivalence.symm, IsRex.inv F, IsRex.of_isEquivalence F,
    ⟨F.asEquivalence.unitIso.symm⟩⟩

/-- Over `⟨1⟩` the products of objects are a Kelly product. -/
private theorem isKelly_gen (r : m ⟶ (1 : ℕ)) :
    IsKelly {i | r.hom.toFun i.succ = (0 : Fin 1).succ} (K.gen r) := by
  obtain ⟨e, he, he', ⟨a⟩⟩ := exists_eval (K := K) r
  exact ((K.isKelly r (0 : Fin 1)).comp_equivalence e he he').of_iso
    (Functor.isoWhiskerLeft (K.gen r) a)

/-- Functors over a map to `⟨1⟩` are right exact in the variables over the point. -/
private theorem isMultiRex_of_isStep {k : SegalGamma} {r : m ⟶ k} {g : k ⟶ (1 : ℕ)}
    {T : K.Fam r ⥤ K.Fam (r ≫ g)} (hT : K.IsStep g T) :
    IsMultiRex {i | g.hom.toFun i.succ = (0 : Fin 1).succ} T := by
  obtain ⟨e, he, -, ⟨a⟩⟩ := exists_eval (K := K) (r ≫ g)
  exact ((hT (0 : Fin 1)).comp he).of_iso (Functor.isoWhiskerLeft T a)

private theorem disjoint_fibres {k : SegalGamma} (r : m ⟶ k) :
    Pairwise fun l l' : Fin k => Disjoint {i : Fin m | r.hom.toFun i.succ = l.succ}
      {i : Fin m | r.hom.toFun i.succ = l'.succ} :=
  fun _ _ h => Set.disjoint_left.2 fun _ hi hi' => h (Fin.succ_injective _ (hi.symm.trans hi'))

private theorem segalMorphism_eq_iff {k : ℕ} (j : Fin k) (x : Fin (k + 1)) :
    (SegalGamma.segalMorphism k j).hom.toFun x = (0 : Fin 1).succ ↔ x = j.succ := by
  change (if x.val = j.succ.val then 1 else 0 : Fin 2) = 1 ↔ _
  rw [Fin.ext_iff (a := x)]
  split_ifs with h <;> simp [h, -Fin.val_succ]

/-- The products of objects over one point are a Kelly product of the variables over it. -/
private theorem isKelly_segal {k : ℕ} (r : m ⟶ k) (j : Fin k) :
    IsKelly {i | r.hom.toFun i.succ = j.succ} (K.gen (r ≫ SegalGamma.segalMorphism k j)) := by
  convert isKelly_gen (K := K) (r ≫ SegalGamma.segalMorphism k j) using 3
  exact (segalMorphism_eq_iff j _).symm

/-- Families of objects are known by their parts, each component by the part over its point. -/
private theorem exists_inverse {k : ℕ} {r : m ⟶ k}
    {T : ∀ j : Fin k, K.Fam r ⥤ K.Fam (r ≫ SegalGamma.segalMorphism k j)}
    (hT : ∀ j, K.IsStep (SegalGamma.segalMorphism k j) (T j))
    (e : ∀ j, Nonempty (K.gen r ⋙ T j ≅ K.gen (r ≫ SegalGamma.segalMorphism k j))) :
    ∃ U : ∀ l, (∀ j : Fin k, K.Fam (r ≫ SegalGamma.segalMorphism k j)) ⥤ K.prod r l,
      (∀ l, IsMultiRex {l} (U l)) ∧ Nonempty (𝟭 _ ≅ Functor.pi' T ⋙ Functor.pi' U) ∧
        Nonempty (Functor.pi' U ⋙ Functor.pi' T ≅ 𝟭 _) ∧
        Nonempty (Functor.pi' (fun j => K.gen (r ≫ SegalGamma.segalMorphism k j)) ⋙
          Functor.pi' U ≅ K.gen r) := by
  have h1 := isKelly_segal (K := K) r
  have h2 : ∀ j, IsMultiRex {j} (T j) := fun j => by
    convert isMultiRex_of_isStep (hT j) using 1
    ext l
    exact Fin.succ_inj.symm.trans (segalMorphism_eq_iff j _).symm
  choose U hU a using fun l => exists_extension_pi_small (disjoint_fibres r) h1 (R := {l})
    (T := K.box r l) (by simpa using (K.isKelly r l).isMultiRex)
  have b1 : Functor.pi' (fun j => K.gen (r ≫ SegalGamma.segalMorphism k j)) ≅
    K.gen r ⋙ Functor.pi' T := NatIso.pi' fun j => (e j).some.symm
  have b2 : Functor.pi' (fun j => K.gen (r ≫ SegalGamma.segalMorphism k j)) ⋙ Functor.pi' U ≅
    K.gen r := NatIso.pi' fun j => (a j).some
  have h3 : ∀ l, IsMultiRex {l} (Functor.pi' T ⋙ U l) := fun l => by
    simpa using IsMultiRex.pi_comp (fun _ _ h => Set.disjoint_singleton.2 h) h2 (hU l)
  have h4 : ∀ l, IsMultiRex {l} (Functor.pi' U ⋙ T l) := fun l => by
    simpa using IsMultiRex.pi_comp (fun _ _ h => Set.disjoint_singleton.2 h) hU (h2 l)
  have i1 : ∀ l, Nonempty (Pi.eval _ l ≅ Functor.pi' T ⋙ U l) := fun l =>
    nonempty_iso (existsUnique_whiskerLeft_pi_small (disjoint_fibres r) (K.isKelly r) (R := {l}))
      (isKelly_eval l).isMultiRex (h3 l) ((a l).some.symm ≪≫ Functor.isoWhiskerRight b1 (U l))
  have i2 : ∀ l, Nonempty (Functor.pi' U ⋙ T l ≅ Pi.eval _ l) := fun l =>
    nonempty_iso (existsUnique_whiskerLeft_pi_small (disjoint_fibres r) h1 (R := {l}))
      (h4 l) (isKelly_eval l).isMultiRex (Functor.isoWhiskerRight b2 (T l) ≪≫ (e l).some)
  exact ⟨U, hU, ⟨NatIso.pi' fun l => (i1 l).some⟩, ⟨NatIso.pi' fun l => (i2 l).some⟩, ⟨b2⟩⟩

/-- The functors to the categories over the points are jointly an equivalence. -/
theorem isEquivalence_of_isStep {k : ℕ} {r : m ⟶ k}
    {T : ∀ j : Fin k, K.Fam r ⥤ K.Fam (r ≫ SegalGamma.segalMorphism k j)}
    (hT : ∀ j, K.IsStep (SegalGamma.segalMorphism k j) (T j))
    (e : ∀ j, Nonempty (K.gen r ⋙ T j ≅ K.gen (r ≫ SegalGamma.segalMorphism k j))) :
    (Functor.pi' T).IsEquivalence := by
  obtain ⟨U, -, ⟨a⟩, ⟨b⟩, -⟩ := exists_inverse hT e
  exact .mk' (Functor.pi' U) a b

/-- Functors over maps to `⟨1⟩` are Kelly products of the variables that are not forgotten. -/
theorem exists_isKelly_of_isStep {k : SegalGamma} {r : m ⟶ k} {g : k ⟶ (1 : ℕ)}
    {T : ∀ j : Fin k, K.Fam r ⥤ K.Fam (r ≫ SegalGamma.segalMorphism k j)}
    (hT : ∀ j, K.IsStep (SegalGamma.segalMorphism k j) (T j))
    (e : ∀ j, Nonempty (K.gen r ⋙ T j ≅ K.gen (r ≫ SegalGamma.segalMorphism k j)))
    {G : K.Fam r ⥤ K.Fam (r ≫ g)} (hG : K.IsStep g G)
    (e' : Nonempty (K.gen r ⋙ G ≅ K.gen (r ≫ g))) :
    ∃ q : (∀ j : Fin k, K.Fam (r ≫ SegalGamma.segalMorphism k j)) ⥤ K.Fam (r ≫ g),
      Nonempty (Functor.pi' T ⋙ q ≅ G) ∧ IsKelly {j | g.hom.toFun j.succ ≠ 0} q := by
  obtain ⟨U, hU, ⟨a⟩, -, ⟨b⟩⟩ := exists_inverse hT e
  have h1 : ∀ x : Fin 2, x ≠ 0 ↔ x = (0 : Fin 1).succ := by decide
  have h2 : (⋃ l ∈ {j : Fin k | g.hom.toFun j.succ ≠ 0},
      {i : Fin m | r.hom.toFun i.succ = l.succ}) =
      {i | (r ≫ g).hom.toFun i.succ = (0 : Fin 1).succ} := by
    ext i
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨l, h, hl⟩
      exact (congrArg g.hom.toFun hl).trans ((h1 _).1 h)
    · intro h
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 fun h' : r.hom.toFun i.succ = 0 =>
        (h1 _).2 h ((congrArg g.hom.toFun h').trans g.hom.map_point)
      exact ⟨l, (h1 _).2 ((congrArg g.hom.toFun hl).trans h), hl.symm⟩
  refine ⟨Functor.pi' U ⋙ G, ⟨Functor.isoWhiskerRight a.symm G⟩,
    isKelly_of_pi_comp (disjoint_fibres r) (isKelly_segal r) ?_ ?_⟩
  · have h3 := IsMultiRex.pi_comp (fun _ _ h => Set.disjoint_singleton.2 h) hU
      (isMultiRex_of_isStep hG)
    rw [Set.biUnion_of_singleton] at h3
    exact (Set.ext fun j => h1 _ : {j : Fin k | g.hom.toFun j.succ ≠ 0} = _) ▸ h3
  · rw [h2]
    exact (isKelly_gen (r ≫ g)).of_iso (e'.some.symm ≪≫ Functor.isoWhiskerRight b.symm G)

/-- The Kelly product of a single category is the category. -/
theorem exists_equivalence (j : Fin m) :
    ∃ e : A j ≌ K.Fam (SegalGamma.segalMorphism m j), e.functor.Additive ∧ e.functor.Linear ℂ := by
  set r := SegalGamma.segalMorphism m j
  have hr : ∀ l : Fin 1, {i : Fin m | r.hom.toFun i.succ = l.succ} = {j} := fun l => by
    obtain rfl := Subsingleton.elim l 0
    ext i
    exact (segalMorphism_eq_iff j _).trans Fin.succ_inj
  have h1 : ∀ l, IsMultiRex {j} (K.box r l) := fun l => hr l ▸ (K.isKelly r l).isMultiRex
  obtain ⟨φ, α, γ, hφ, hγ⟩ := exists_counit (A := fun i => A i) j
  have h2 : ∀ l, IsRex (φ ⋙ K.box r l) := fun l => (h1 l).isRex j rfl φ hφ
  have h3 : IsIso (Functor.whiskerRight γ (K.box r (0 : Fin 1))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun x => (h1 _).isIso_map _ fun i hi => by
      obtain rfl : i = j := hi
      rw [hγ]
      exact NatIso.hom_app_isIso α _
  have i3 := asIso (Functor.whiskerRight γ (K.box r (0 : Fin 1)))
  obtain ⟨G, hG, ⟨a⟩⟩ := exists_extension_pi_small (disjoint_fibres r) (K.isKelly r)
    (R := {(0 : Fin 1)}) (T := Pi.eval (fun i => A i) j) (by
      simpa [hr] using (isKelly_eval (A := fun i => A i) j).isMultiRex)
  have h4 : ∀ l, Nonempty (G ⋙ φ ⋙ K.box r l ≅ Pi.eval _ l) := fun l => by
    obtain rfl := Subsingleton.elim l (0 : Fin 1)
    exact nonempty_iso
      (existsUnique_whiskerLeft_pi_small (disjoint_fibres r) (K.isKelly r) (R := {(0 : Fin 1)}))
      (hG.comp (h2 0)) (isKelly_eval (0 : Fin 1)).isMultiRex
      (Functor.isoWhiskerRight a (φ ⋙ K.box r (0 : Fin 1)) ≪≫ i3)
  exact ⟨.mk (φ ⋙ K.gen r) G (Functor.isoWhiskerLeft φ a ≪≫ α).symm
    (NatIso.pi' fun l => (h4 l).some), ⟨funext fun l => (h2 l).additive.map_add⟩,
    ⟨fun f z => funext fun l => (h2 l).linear.map_smul f z⟩⟩

end FibreProducts

end FurtherProofs.CatC
