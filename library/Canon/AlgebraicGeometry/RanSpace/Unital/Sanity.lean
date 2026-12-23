import Canon.AlgebraicGeometry.RanSpace.Unital
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Pi.Basic

namespace ComplementaryLemmas.RanSubsetPair

universe v w v₁ u₁ u

open CategoryTheory AlgebraicGeometry

noncomputable section Const

variable {J : Type u₁} [Category.{v₁} J] (V : Cat.{v, w})

/-- A lax section of the constant diagram `V` on `J` is a functor `J ⥤ V`. -/
def laxSectionConstToFunctor : LaxSection ((Functor.const J).obj V) ⥤ (J ⥤ V) where
  obj s :=
    { obj := s.obj
      map φ := s.map φ
      map_id j := s.map_id j
      map_comp φ ψ := (s.map_comp φ ψ).trans (Category.id_comp _) }
  map τ := { app := τ.app, naturality := fun _ _ φ => τ.naturality φ }

/-- A functor `J ⥤ V` is a lax section of the constant diagram `V` on `J`. -/
def functorToLaxSectionConst : (J ⥤ V) ⥤ LaxSection ((Functor.const J).obj V) where
  obj G :=
    { obj := G.obj
      map φ := G.map φ
      map_id j := G.map_id j
      map_comp φ ψ := (G.map_comp φ ψ).trans (Category.id_comp _).symm }
  map τ := ⟨τ.app, fun φ => τ.naturality φ⟩

/-- The lax limit of the constant diagram `V` on `J` is the category of functors
`J ⥤ V`. -/
def laxSectionConstEquivalence : LaxSection ((Functor.const J).obj V) ≌ (J ⥤ V) where
  functor := laxSectionConstToFunctor V
  inverse := functorToLaxSectionConst V
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := (Category.comp_id _).trans ((laxSectionConstToFunctor V).map_id _)

/-- A morphism of lax sections of a constant diagram with invertible components is
invertible. -/
theorem isIso_of_isIso_app {s s' : LaxSection ((Functor.const J).obj V)} (τ : s ⟶ s')
    (h : ∀ j, IsIso (C := V) (τ.app j)) : IsIso τ := by
  have : ∀ j, IsIso (((laxSectionConstToFunctor V).map τ).app j) := h
  have : IsIso ((laxSectionConstToFunctor V).map τ) := NatIso.isIso_of_isIso_app _
  have : (laxSectionConstToFunctor (J := J) V).IsEquivalence :=
    (laxSectionConstEquivalence V).isEquivalence_functor
  exact isIso_of_reflects_iso τ (laxSectionConstToFunctor V)

end Const

noncomputable section FibreDMod

variable (P : Type u) (V : Cat.{v, w})

/-- The description of GLC II §C.1.9: a D-module on `Ran ×_{Ran^untl} Ran^{⊆,untl}` with values in
`V` is a functor on the pairs `S ⊆ T`, the arrows being the inclusions `T ⊆ T'`. -/
theorem nonempty_fibreDMod_equivalence :
    Nonempty (RanSubsetPair.FibreDMod P V ≌ (RanSubsetPair P ⥤ V)) :=
  ⟨laxSectionConstEquivalence V⟩

/-- Every functor on the pairs `S ⊆ T` comes from a D-module: one whose values, read off by `t^!`,
are those of the functor. Fails if the maps `c_{S⊆T} → c_{S⊆T'}` must be invertible. -/
theorem exists_fibreDMod_restriction_iso (G : RanSubsetPair P ⥤ V) :
    ∃ s : RanSubsetPair.FibreDMod P V, ∀ q : RanSubsetPair P,
      Nonempty (((RanSubsetPair.restriction P V).obj s).obj.obj ⟨q⟩ ≅ G.obj q) :=
  ⟨(functorToLaxSectionConst V).obj G, fun _ => ⟨Iso.refl _⟩⟩

/-- `t^!` is faithful. -/
theorem restriction_faithful : (RanSubsetPair.restriction P V).Faithful where
  map_injective h := LaxSection.Hom.ext (funext fun q => congrArg (fun σ => σ.hom.app ⟨q⟩) h)

/-- `t^!` is conservative. -/
theorem restriction_reflectsIsomorphisms :
    (RanSubsetPair.restriction P V).ReflectsIsomorphisms where
  reflects {s s'} τ h := isIso_of_isIso_app V τ fun q => by
    have h' := (ObjectProperty.ι _ ⋙ laxSectionConstToFunctor (J := Discrete (RanSubsetPair P)) V ⋙
      (evaluation _ _).obj ⟨q⟩).map_isIso ((RanSubsetPair.restriction P V).map τ)
    exact h'

variable {P} in
/-- The pair `S ⊆ S`. -/
abbrev diagPair (S : {S : Finset P // S.Nonempty}) : RanSubsetPair P :=
  ⟨S.1, S.1, S.2, Finset.Subset.refl _⟩

variable {P} in
/-- The arrow `(S ⊆ S) → (S ⊆ T)`. -/
def fromDiag (q : RanSubsetPair P) : diagPair ⟨q.small, q.nonempty⟩ ⟶ q :=
  homOfLE ⟨rfl, q.le⟩

variable {P} in
/-- The functor `(S ⊆ T) ↦ S`, to a discrete category, as `S` is fixed along arrows. -/
def smallFunctor : RanSubsetPair P ⥤ Discrete {S : Finset P // S.Nonempty} where
  obj q := ⟨q.small, q.nonempty⟩
  map φ := Discrete.eqToHom (Subtype.ext (leOfHom φ).1)

variable {P} in
/-- Out of a functor on the pairs `S ⊆ T` that inverts all arrows, a transformation is
given by its components at the pairs `S ⊆ S`. -/
theorem exists_natTrans_of_isIso {C : Type*} [Category C] {G G' : RanSubsetPair P ⥤ C}
    [∀ q, IsIso (G.map (fromDiag q))] (g : ∀ S, G.obj (diagPair S) ⟶ G'.obj (diagPair S)) :
    ∃ τ : G ⟶ G', ∀ S, τ.app (diagPair S) = g S := by
  refine ⟨{ app q := inv (G.map (fromDiag q)) ≫ g ⟨q.small, q.nonempty⟩ ≫ G'.map (fromDiag q)
            naturality := ?_ }, fun S => ?_⟩
  · rintro ⟨S, T, hS, hT⟩ ⟨S', T', hS', hT'⟩ φ
    obtain rfl : S = S' := (leOfHom φ).1
    have e : fromDiag ⟨S, T', hS', hT'⟩ = fromDiag ⟨S, T, hS, hT⟩ ≫ φ := Subsingleton.elim _ _
    simp only [Category.assoc]
    rw [IsIso.eq_inv_comp, ← G'.map_comp, ← e, ← Category.assoc, ← G.map_comp, ← e,
      IsIso.hom_inv_id_assoc]
  · have e (H : RanSubsetPair P ⥤ C) : H.map (fromDiag (diagPair S)) = 𝟙 (H.obj (diagPair S)) :=
      (congrArg H.map (Subsingleton.elim _ _)).trans (H.map_id _)
    exact (IsIso.inv_comp_eq _).2 ((congrArg (fun f => g S ≫ f) (e G')).trans
      ((Category.comp_id _).trans ((congrArg (fun f => f ≫ g S) (e G)).trans
        (Category.id_comp _)).symm))

/-- The values `(c_{S⊆S})_S` of a D-module whose maps `c_{S⊆T} → c_{S⊆T'}` are
invertible. -/
def strictFibreDModToRan :
    (LaxSection.isStrict ((Functor.const (RanSubsetPair P)).obj V)).FullSubcategory ⥤
      ({S : Finset P // S.Nonempty} → V) where
  obj s S := s.obj.obj (diagPair S)
  map τ S := τ.hom.app (diagPair S)

/-- The D-modules all of whose maps `c_{S⊆T} → c_{S⊆T'}` are invertible, `D-mod(−)^strict` of GLC
II §C.1.10, are no more than families of objects of `V` indexed by the non-empty finite sets `S`:
the set `T` plays no part in them. So they are not all D-modules on
`Ran ×_{Ran^untl} Ran^{⊆,untl}`. -/
theorem strictFibreDModToRan_isEquivalence : (strictFibreDModToRan P V).IsEquivalence where
  faithful := ⟨fun {s s' τ τ'} h => ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun q => by
    have hs := s.property (fromDiag q)
    have h1 := τ.hom.naturality (fromDiag q)
    have h2 := τ'.hom.naturality (fromDiag q)
    have h3 : τ.hom.app _ = τ'.hom.app _ := congrFun h ⟨q.small, q.nonempty⟩
    rw [h3, ← h2] at h1
    exact (cancel_epi _).1 h1))⟩
  full := ⟨fun {s s'} g => by
    have hG : ∀ q, IsIso (((laxSectionConstToFunctor V).obj s.obj).map (fromDiag q)) :=
      fun q => s.property (fromDiag q)
    obtain ⟨τ, hτ⟩ := exists_natTrans_of_isIso (G := (laxSectionConstToFunctor V).obj s.obj)
      (G' := (laxSectionConstToFunctor V).obj s'.obj) g
    exact ⟨ObjectProperty.homMk ((functorToLaxSectionConst V).map τ), funext hτ⟩⟩
  essSurj := ⟨fun Y => ⟨⟨(functorToLaxSectionConst V).obj (smallFunctor ⋙ Discrete.functor Y),
    fun _ _ φ => (Discrete.functor Y).map_isIso (smallFunctor.map φ)⟩, ⟨Iso.refl _⟩⟩⟩

/-- The set `T` of points, a functor on the pairs `S ⊆ T`. -/
def bigPoints : RanSubsetPair P ⥤ Type u where
  obj q := q.big
  map φ := ↾fun x => ⟨x.1, (leOfHom φ).2 x.2⟩

/-- An example: `c_{S⊆T} = k^T`, the sum of one copy of the field `k` for each point of `T`, with
the inclusions `k^T → k^{T'}`. Such an inclusion is invertible only if `T = T'`. -/
theorem exists_fibreDMod_isIso_iff (k : Type u) [Field k] :
    ∃ s : RanSubsetPair.FibreDMod P (Cat.of (ModuleCat.{u} k)),
      (∀ q, s.obj q = ModuleCat.of k (q.big →₀ k)) ∧
      ∀ ⦃q q' : RanSubsetPair P⦄ (φ : q ⟶ q'), IsIso (s.map φ) ↔ q.big = q'.big := by
  let G : RanSubsetPair P ⥤ ModuleCat.{u} k := bigPoints P ⋙ ModuleCat.free k
  refine ⟨(functorToLaxSectionConst _).obj G, fun _ => rfl,
    fun q q' φ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h : IsIso (G.map φ) := h
    by_contra hne
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ q'.big, x ∉ q.big := by
      by_contra! hsub
      exact hne (Finset.Subset.antisymm (leOfHom φ).2 hsub)
    obtain ⟨v, hv⟩ := ((ConcreteCategory.isIso_iff_bijective (G.map φ)).1 h).2
      (Finsupp.single (⟨x, hx⟩ : q'.big) (1 : k))
    have h0 : Finsupp.mapDomain (fun y : q.big => (⟨y.1, (leOfHom φ).2 y.2⟩ : q'.big)) v ⟨x, hx⟩ =
        0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => hx' (by
        obtain rfl : y.1 = x := congrArg Subtype.val hy
        exact y.2)
    exact zero_ne_one (h0.symm.trans
      ((DFunLike.congr_fun (F := q'.big →₀ k) hv ⟨x, hx⟩).trans Finsupp.single_eq_same))
  · have h' : q' ≤ q := ⟨(leOfHom φ).1.symm, h.ge⟩
    have : IsIso φ := ⟨homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact G.map_isIso φ

end FibreDMod

section FibreDModLoc

variable (P : Type u) (V : Cat.{u, u}) (S : Finset P)

/-- Over a fixed `S`, a D-module with values in `V` is a functor on the sets `T ⊇ S`. -/
theorem nonempty_fibreDModLoc_equivalence :
    Nonempty (RanSubsetPair.FibreDModLoc P V S ≌ (RanSubsetPair.Fibre P S ⥤ V)) :=
  ⟨laxSectionConstEquivalence V⟩

/-- Every functor on the sets `T ⊇ S` comes from a D-module: one whose values, read off by the
fibre of `t^!` at `S`, are those of the functor. Fails if the maps `c_T → c_{T'}` must be
invertible. -/
theorem exists_fibreDModLoc_restriction_iso (G : RanSubsetPair.Fibre P S ⥤ V) :
    ∃ s : RanSubsetPair.FibreDModLoc P V S, ∀ T,
      Nonempty ((RanSubsetPair.restrictionLoc P V S).obj s T ≅ G.obj T) :=
  ⟨(functorToLaxSectionConst V).obj G, fun _ => ⟨Iso.refl _⟩⟩

/-- There is a D-module over `S` with values in `V` exactly if `V` has an object: a D-module has a
value at `T = S`, and every object of `V` is the value of a constant one. -/
theorem nonempty_fibreDModLoc_iff : Nonempty (RanSubsetPair.FibreDModLoc P V S) ↔ Nonempty V :=
  ⟨fun ⟨s⟩ => ⟨s.obj ⟨S, Finset.Subset.refl S⟩⟩,
    fun ⟨c⟩ => ⟨(functorToLaxSectionConst V).obj ((Functor.const _).obj c)⟩⟩

/-- An example: let `S` consist of all points of a finite set `P`. The only set `T ⊇ S` is then `S`
itself, and a D-module over `S` with values in `V` is an object of `V`. -/
theorem nonempty_fibreDModLoc_univ_equivalence [Fintype P] :
    Nonempty (RanSubsetPair.FibreDModLoc P V Finset.univ ≌ V) := by
  obtain ⟨e⟩ := (equiv_punit_iff_unique.{u} (C := RanSubsetPair.Fibre P Finset.univ)).2
    ⟨⟨⟨Finset.univ, Finset.Subset.refl _⟩⟩, fun T T' => ⟨⟨⟨homOfLE fun x _ =>
      T'.2 (Finset.mem_univ x)⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩
  exact ⟨((laxSectionConstEquivalence V).trans e.congrLeft).trans Functor.equiv⟩

end FibreDModLoc

section FibreDModSheaf

variable {P : Type u} {S S' : Finset P}

/-- The insertions of the sheaf `S ↦ D-mod` lose the values at the sets `T` that do not contain
`S'`, so they are not equivalences. With values in the sets of points, `T ↦ T` and `T ↦ T ∪ S'`
agree on the sets `T ⊇ S'`, but not at `T = S`. Fails if the maps `c_T → c_{T'}` must be
invertible. -/
theorem exists_fibreDModSheaf_ins_eq (h : S ⊂ S') :
    ∃ F : RanSubsetPair.FibreDModLoc P (Cat.of (Set P)) S ⥤
        RanSubsetPair.FibreDModLoc P (Cat.of (Set P)) S',
      ((RanSubsetPair.fibreDModSheaf P (Cat.of (Set P))).ins h.1).hom = nerveMap F ∧
      ¬ F.IsEquivalence := by
  refine ⟨RanSubsetPair.FibreDModLoc.ins _ h.1, rfl, fun hF => ?_⟩
  let G (R : Finset P) : RanSubsetPair.Fibre P S ⥤ Set P :=
    Monotone.functor (f := fun T => (↑T.1 ∪ ↑R : Set P))
      fun _ _ hT => Set.union_subset_union_left _ (Finset.coe_subset.2 hT)
  let s (R : Finset P) : RanSubsetPair.FibreDModLoc P (Cat.of (Set P)) S :=
    (functorToLaxSectionConst (Cat.of (Set P))).obj (G R)
  let f : RanSubsetPair.fibreIncl h.1 ⋙ G S' ⟶ RanSubsetPair.fibreIncl h.1 ⋙ G ∅ :=
    { app T := homOfLE ((Set.union_subset le_rfl (Finset.coe_subset.2 T.2)).trans
        Set.subset_union_left) }
  let f' : (RanSubsetPair.FibreDModLoc.ins _ h.1).obj (s S') ⟶
      (RanSubsetPair.FibreDModLoc.ins _ h.1).obj (s ∅) :=
    (functorToLaxSectionConst (Cat.of (Set P))).map f
  let g : (G S').obj ⟨S, Finset.Subset.refl S⟩ ⟶ (G ∅).obj ⟨S, Finset.Subset.refl S⟩ :=
    ((RanSubsetPair.FibreDModLoc.ins _ h.1).preimage f').app ⟨S, Finset.Subset.refl S⟩
  exact h.2 fun x hx => by simpa [G] using leOfHom g (Or.inr hx)

end FibreDModSheaf

end ComplementaryLemmas.RanSubsetPair
