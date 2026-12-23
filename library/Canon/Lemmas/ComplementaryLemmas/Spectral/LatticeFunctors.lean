import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Maps of abelian groups are maps of commutative monoids

A functor on the opposite of the category of lattices that preserves finite products is an abelian
group object, and its restriction to the lattices of pointed maps `⟨n⟩ → ℤ` is the underlying
commutative monoid object.  A map between the monoid objects is compatible with sums, hence with
differences, so it comes from exactly one map between the abelian group objects.

## Main results

* `ComplementaryLemmas.LatticeFunctors.bijective_whiskerLeft_pointedHom`
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas.LatticeFunctors

open AbLattice

/-- The lattice of pointed maps `⟨n⟩ → ℤ`. -/
abbrev power (n : ℕ) : AbLattice.{u}ᵒᵖ :=
  pointedHom.obj (AsSmall.up.obj (show FinBasedSet.Skel from n))

/-- Composition with a pointed map. -/
abbrev act {m n : ℕ} (f : (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n)) :
    power.{u} m ⟶ power n :=
  pointedHom.map (AsSmall.up.map f)

/-- The value of a map of lattices at a pointed map. -/
abbrev value {m n : ℕ} (φ : power.{u} m ⟶ power n) : pointedIntMaps.{u} n →+ pointedIntMaps.{u} m :=
  φ.unop.hom.hom

/-- Maps of lattices of pointed maps are equal when they have equal values. -/
theorem hom_ext {m n : ℕ} {φ ψ : power.{u} m ⟶ power n}
    (h : ∀ e i, (value φ e).1 (some i) = (value ψ e).1 (some i)) : φ = ψ := by
  refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (AddCommGrpCat.ext fun e =>
    Subtype.ext (funext fun o => ?_)))
  cases o with
  | none =>
    exact (AddMonoidHom.mem_ker.1 (value φ e).2).trans (AddMonoidHom.mem_ker.1 (value ψ e).2).symm
  | some i => exact h e i

/-- The pointed map `⟨1⟩ → ⟨n⟩` with value `i`. -/
def incl {n : ℕ} (i : Fin n) :
    (show FinBasedSet.Skel from (1 : ℕ)) ⟶ (show FinBasedSet.Skel from n) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.map fun _ => i, rfl⟩)

/-- The inclusions and the projections of the powers are orthogonal. -/
theorem act_incl_comp_act_rho {n : ℕ} (i j : Fin n) :
    act.{u} (incl i) ≫ act (FinBasedSet.rho n j) = if i = j then 𝟙 _ else 0 := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    refine hom_ext fun e k => ?_
    change e.1 (if i = i then some 0 else none) = e.1 (some k)
    rw [if_pos rfl, Subsingleton.elim k 0]
  · rw [if_neg h]
    refine hom_ext fun e k => ?_
    change e.1 (if i = j then some 0 else none) = 0
    rw [if_neg h]
    exact AddMonoidHom.mem_ker.1 e.2

/-- One value of a map of lattices, as an additive function of the map. -/
def valueAt {m n : ℕ} (e : pointedIntMaps.{u} n) (o : Option (Fin m)) :
    (power.{u} m ⟶ power n) →+ ULift.{u} ℤ where
  toFun φ := (value φ e).1 o
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The projections of a power, followed by the inclusions, add up to the identity. -/
theorem sum_act {n : ℕ} :
    ∑ i : Fin n, act.{u} (FinBasedSet.rho n i) ≫ act (incl i) = 𝟙 _ := by
  refine hom_ext fun e k => (map_sum (valueAt e (some k)) _ _).trans ?_
  refine (Finset.sum_eq_single k (fun i _ hi => ?_) fun h => (h (Finset.mem_univ k)).elim).trans ?_
  · change e.1 ((if k = i then some 0 else none).map fun _ => i) = 0
    rw [if_neg hi.symm]
    exact AddMonoidHom.mem_ker.1 e.2
  · change e.1 ((if k = k then some 0 else none).map fun _ => k) = e.1 (some k)
    rw [if_pos rfl]
    rfl

/-- The maps of the lattice of pointed maps `⟨1⟩ → ℤ` are the multiples of the identity. -/
theorem exists_eq_zsmul (φ : power.{u} 1 ⟶ power 1) : ∃ c : ℤ, φ = c • 𝟙 _ := by
  let g : pointedIntMaps.{u} 1 := ⟨fun o => o.elim 0 fun _ => ⟨1⟩, rfl⟩
  refine ⟨((value φ g).1 (some 0)).down, hom_ext fun e i => ?_⟩
  have he : e = (e.1 (some 0)).down • g := by
    refine Subtype.ext (funext fun o => ?_)
    cases o with
    | none =>
      exact (AddMonoidHom.mem_ker.1 e.2).trans
        (AddMonoidHom.mem_ker.1 ((e.1 (some 0)).down • g).2).symm
    | some i => exact ULift.ext _ _ ((congrArg (fun j => (e.1 (some j)).down)
        (Subsingleton.elim i 0)).trans (mul_one _).symm)
  refine Eq.trans ?_ (map_zsmul (valueAt e (some i)) _ _).symm
  have h := congrArg (fun e' => (value φ e').1 (some i)) he
  refine h.trans ((congrArg (fun e' => e'.1 (some i)) (map_zsmul (value φ) _ g)).trans ?_)
  obtain rfl := Subsingleton.elim i 0
  exact ULift.ext _ _ (mul_comm _ _)

/-- The lattice of pointed maps `⟨n⟩ → ℤ` is the `n`-fold product of the one of pointed maps
`⟨1⟩ → ℤ`. -/
def isLimitFan (n : ℕ) :
    IsLimit (Fan.mk (power.{u} n) fun i : Fin n => act (FinBasedSet.rho n i)) :=
  (isBilimitOfTotal
    { pt := power.{u} n
      π i := act (FinBasedSet.rho n i)
      ι i := act (incl i)
      ι_π i j := (act_incl_comp_act_rho i j).trans (by split_ifs <;> rfl) } sum_act).isLimit

/-- The pointed map `⟨2⟩ → ⟨1⟩` that sends both points to `1`. -/
def fold : (show FinBasedSet.Skel from (2 : ℕ)) ⟶ (show FinBasedSet.Skel from (1 : ℕ)) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.map fun _ => 0, rfl⟩)

/-- The projections of the product of two copies. -/
abbrev proj (i : Fin 2) : power.{u} 2 ⟶ power 1 :=
  act (FinBasedSet.rho 2 i)

/-- The fold map adds the two coordinates. -/
theorem act_fold : act.{u} fold = proj 0 + proj 1 := by
  refine hom_ext fun e k => Eq.trans ?_ (map_add (valueAt e (some k)) (proj 0) (proj 1)).symm
  change e.1 (some 0) = e.1 (if k = 0 then some 0 else none) + e.1 (if k = 1 then some 0 else none)
  have h₀ : e.1 none = 0 := AddMonoidHom.mem_ker.1 e.2
  fin_cases k
  · exact ((congrArg (e.1 (some 0) + ·) h₀).trans (add_zero _)).symm
  · exact ((congrArg (· + e.1 (some 0)) h₀).trans (zero_add _)).symm

/-- The map to the product of two copies with given components. -/
def pair {m : ℕ} (φ ψ : power.{u} m ⟶ power 1) : power.{u} m ⟶ power 2 :=
  φ ≫ act (incl 0) + ψ ≫ act (incl 1)

/-- The first component of a pair. -/
theorem pair_proj_zero {m : ℕ} (φ ψ : power.{u} m ⟶ power 1) : pair φ ψ ≫ proj 0 = φ := by
  rw [pair, Preadditive.add_comp, Category.assoc, Category.assoc, act_incl_comp_act_rho,
    act_incl_comp_act_rho, if_pos rfl, if_neg (by decide), Category.comp_id, comp_zero, add_zero]

/-- The second component of a pair. -/
theorem pair_proj_one {m : ℕ} (φ ψ : power.{u} m ⟶ power 1) : pair φ ψ ≫ proj 1 = ψ := by
  rw [pair, Preadditive.add_comp, Category.assoc, Category.assoc, act_incl_comp_act_rho,
    act_incl_comp_act_rho, if_pos rfl, if_neg (by decide), Category.comp_id, comp_zero, zero_add]

/-- Composition with a pair. -/
theorem comp_pair {l m : ℕ} (χ : power.{u} l ⟶ power m) (φ ψ : power.{u} m ⟶ power 1) :
    χ ≫ pair φ ψ = pair (χ ≫ φ) (χ ≫ ψ) := by
  rw [pair, pair, Preadditive.comp_add, Category.assoc, Category.assoc]

/-- The pair of the two projections is the identity. -/
theorem pair_proj : pair.{u} (proj 0) (proj 1) = 𝟙 _ := by
  rw [← sum_act, Fin.sum_univ_two]
  rfl

section Natural

variable {D : Type*} [Category* D] {F G : AbLattice.{u}ᵒᵖ ⥤ D}
  (σ : pointedHom ⋙ F ⟶ pointedHom ⋙ G)

/-- The component of a map of monoid objects at `⟨n⟩`. -/
abbrev component (n : ℕ) : F.obj (power n) ⟶ G.obj (power n) :=
  σ.app (AsSmall.up.obj (show FinBasedSet.Skel from n))

/-- The maps of lattices with which a map of monoid objects is compatible. -/
def IsNatural {m n : ℕ} (φ : power.{u} m ⟶ power n) : Prop :=
  F.map φ ≫ component σ n = component σ m ≫ G.map φ

variable {σ}

/-- A map of monoid objects is compatible with the maps of finite pointed sets. -/
theorem isNatural_act {m n : ℕ}
    (f : (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n)) :
    IsNatural σ (act f) :=
  σ.naturality _

/-- Compatibility passes to composites. -/
theorem IsNatural.comp {l m n : ℕ} {φ : power.{u} l ⟶ power m} {ψ : power m ⟶ power n}
    (hφ : IsNatural σ φ) (hψ : IsNatural σ ψ) : IsNatural σ (φ ≫ ψ) := by
  rw [IsNatural, F.map_comp, G.map_comp, Category.assoc, hψ, reassoc_of% hφ]

/-- Compatibility passes to inverses. -/
theorem IsNatural.of_comp {m n : ℕ} {ψ : power.{u} m ⟶ power n} {χ : power n ⟶ power m}
    (hψ : IsNatural σ ψ) (h : χ ≫ ψ = 𝟙 _) (h' : ψ ≫ χ = 𝟙 _) : IsNatural σ χ := by
  have e : component σ m = F.map ψ ≫ component σ n ≫ G.map χ := by
    rw [reassoc_of% hψ, ← G.map_comp, h', G.map_id, Category.comp_id]
  rw [IsNatural, e, ← F.map_comp_assoc, h, F.map_id, Category.id_comp]

variable [PreservesFiniteProducts G]

/-- Compatibility is tested on coordinates. -/
theorem isNatural_of_comp_act_rho {m n : ℕ} {φ : power.{u} m ⟶ power n}
    (h : ∀ i, IsNatural σ (φ ≫ act (FinBasedSet.rho n i))) : IsNatural σ φ := by
  refine (isLimitOfPreserves G (isLimitFan n)).hom_ext fun i => ?_
  have h' := h i.as
  rw [IsNatural, F.map_comp, Category.assoc, isNatural_act (FinBasedSet.rho n i.as), G.map_comp]
    at h'
  exact (Category.assoc _ _ _).trans (h'.trans (Category.assoc _ _ _).symm)

/-- Compatibility passes to pairs. -/
theorem isNatural_pair {m : ℕ} {φ ψ : power.{u} m ⟶ power 1} (hφ : IsNatural σ φ)
    (hψ : IsNatural σ ψ) : IsNatural σ (pair φ ψ) :=
  isNatural_of_comp_act_rho fun i => by
    fin_cases i
    · exact (pair_proj_zero φ ψ).symm ▸ hφ
    · exact (pair_proj_one φ ψ).symm ▸ hψ

/-- Compatibility passes to sums, by the fold map. -/
theorem IsNatural.add {m : ℕ} {φ ψ : power.{u} m ⟶ power 1} (hφ : IsNatural σ φ)
    (hψ : IsNatural σ ψ) : IsNatural σ (φ + ψ) := by
  have h := (isNatural_pair hφ hψ).comp (isNatural_act fold)
  rwa [act_fold, Preadditive.comp_add, pair_proj_zero, pair_proj_one] at h

/-- Compatibility passes to negatives, as the map `(a, b) ↦ (a, a + b)` has an inverse. -/
theorem IsNatural.neg {m : ℕ} {φ : power.{u} m ⟶ power 1} (hφ : IsNatural σ φ) :
    IsNatural σ (-φ) := by
  have hs : IsNatural σ (pair (proj 0) (proj 0 + proj 1)) :=
    isNatural_pair (isNatural_act _) ((isNatural_act _).add (isNatural_act _))
  have ht : IsNatural σ (pair (proj 0) (proj 1 - proj 0)) := hs.of_comp
    (by rw [comp_pair, Preadditive.comp_add, pair_proj_zero, pair_proj_one, add_sub_cancel,
      pair_proj])
    (by rw [comp_pair, Preadditive.comp_sub, pair_proj_zero, pair_proj_one, add_sub_cancel_left,
      pair_proj])
  have h := (hφ.comp (isNatural_act (incl 0))).comp (ht.comp (isNatural_act (FinBasedSet.rho 2 1)))
  rwa [pair_proj_one, Category.assoc, Preadditive.comp_sub, act_incl_comp_act_rho,
    act_incl_comp_act_rho, if_neg (by decide), if_pos rfl, zero_sub, Preadditive.comp_neg,
    Category.comp_id] at h

omit [PreservesFiniteProducts G] in
/-- A map of monoid objects is compatible with zero maps. -/
theorem isNatural_zero {m : ℕ} : IsNatural σ (0 : power.{u} m ⟶ power 1) := by
  have h : act.{u} (InducedCategory.homMk (ObjectProperty.homMk ⟨fun _ => none, rfl⟩) :
      (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from (1 : ℕ))) = 0 :=
    hom_ext fun e _ => AddMonoidHom.mem_ker.1 e.2
  exact h ▸ isNatural_act _

/-- Compatibility passes to finite sums. -/
theorem isNatural_sum {m : ℕ} {ι : Type*} (s : Finset ι) {φ : ι → (power.{u} m ⟶ power 1)}
    (h : ∀ i, IsNatural σ (φ i)) : IsNatural σ (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ _ (fun _ _ => IsNatural.add) isNatural_zero fun i _ => h i

/-- A map of monoid objects is compatible with the maps of the lattice of rank one. -/
theorem isNatural_one (φ : power.{u} 1 ⟶ power 1) : IsNatural σ φ := by
  obtain ⟨c, rfl⟩ := exists_eq_zsmul φ
  have h₁ : IsNatural σ (𝟙 (power.{u} 1)) := by simp [IsNatural]
  induction c with
  | zero => simpa using isNatural_zero
  | succ n h => rw [add_zsmul, one_zsmul]; exact h.add h₁
  | pred n h => rw [sub_zsmul, one_zsmul]; exact h.add h₁.neg

/-- A map of monoid objects is compatible with every map of lattices. -/
theorem isNatural {m n : ℕ} (φ : power.{u} m ⟶ power n) : IsNatural σ φ := by
  refine isNatural_of_comp_act_rho fun i => ?_
  have h := congrArg (· ≫ φ ≫ act (FinBasedSet.rho n i)) (sum_act.{u} (n := m))
  simp only [Preadditive.sum_comp, Category.id_comp, Category.assoc] at h
  rw [← h]
  exact isNatural_sum _ fun j => (isNatural_act _).comp (isNatural_one (act (incl j) ≫ φ ≫ _))

end Natural

/-- A pointed map `⟨n⟩ → ℤ` is a family of `n` integers. -/
def pointedIntMapsEquiv (n : ℕ) : pointedIntMaps.{u} n ≃+ (Fin n → ℤ) where
  toFun e j := (e.1 (some j)).down
  invFun v := ⟨fun o => o.elim 0 fun j => ⟨v j⟩, rfl⟩
  left_inv e := Subtype.ext (funext fun o => by
    cases o; exacts [(AddMonoidHom.mem_ker.1 e.2).symm, rfl])
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Every lattice is isomorphic to one of pointed maps. -/
theorem exists_iso_power (L : AbLattice.{u}ᵒᵖ) : ∃ n, Nonempty (L ≅ power n) := by
  obtain ⟨n, ⟨e⟩⟩ := L.unop.property
  exact ⟨n, ⟨(ObjectProperty.isoMk _
    ((pointedIntMapsEquiv n).trans e.symm).toAddCommGrpIso).op⟩⟩

variable {D : Type*} [Category* D] (F G : AbLattice.{u}ᵒᵖ ⥤ D)

/-- **Maps of abelian groups are maps of commutative monoids.** Restriction to the lattices of
pointed maps is bijective on the natural transformations to a functor that preserves finite
products. -/
theorem bijective_whiskerLeft_pointedHom [PreservesFiniteProducts G] :
    Function.Bijective fun τ : F ⟶ G => Functor.whiskerLeft pointedHom τ := by
  choose n e using exists_iso_power.{u}
  refine ⟨fun τ τ' h => NatTrans.ext (funext fun L => ?_), fun σ => ⟨{
    app L := F.map (e L).some.hom ≫ component σ (n L) ≫ G.map (e L).some.inv
    naturality L L' f := ?_ }, NatTrans.ext (funext fun x => ?_)⟩⟩
  · have h' := NatTrans.congr_app h (AsSmall.up.obj (show FinBasedSet.Skel from (n L : ℕ)))
    dsimp at h'
    rw [← cancel_mono (G.map (e L).some.hom), ← τ.naturality, ← τ'.naturality]
    exact congrArg _ h'
  · have h := isNatural (σ := σ) ((e L).some.inv ≫ f ≫ (e L').some.hom)
    rw [← cancel_epi (F.map (e L).some.inv), ← cancel_mono (G.map (e L').some.hom)]
    simpa [IsNatural, ← Functor.map_comp, ← Functor.map_comp_assoc] using h
  · have h := isNatural (σ := σ) (m := ULift.down x) (e (pointedHom.obj x)).some.hom
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (G.mapIso (e (pointedHom.obj x)).some).hom_inv_id).trans (Category.comp_id _))

end ComplementaryLemmas.LatticeFunctors
