import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.CellLifts
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Discrete
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.AlgExtension

/-!
# Cells of algebras in the direction of the chains

In the direction of the chains of maps between algebras, cells extend from horns to simplices with
given source and target.

## Main results

* `ComparisonTheorems.TCPresentation.hasCellLiftsAt_chain`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat HigherCat.Bridge Supplements.AlgFamilies
open Canon (MultiSimplex MultiSimplicialSpace)

namespace ComparisonTheorems.TCPresentation

/-- A constant map is the constant map at any of its values. -/
theorem IsConstantMap.eq_const {P Y : SSet.{u}} {a : P ⟶ Y} (h : IsConstantMap a) (p : P _⦋0⦌) :
    a = SSet.const (a.app _ p) :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    (h m s (P.map (SimplexCategory.const m.unop ⦋0⦌ 0).op p)).trans
      (NatTrans.naturality_apply a _ p)

/-- The constant maps are constant. -/
theorem isConstantMap_const {P Y : SSet.{u}} (y : Y _⦋0⦌) :
    IsConstantMap (SSet.const y : P ⟶ Y) := fun _ _ _ => rfl

section Shapes

variable {n m : ℕ} {K : MultiSimplex (n + 1 + m)}

/-- The endomorphism in one direction is the identity in the others. -/
theorem toEnd_of_ne {n : ℕ} {K : MultiSimplex n} {t i : Fin n} (h : i ≠ t) (ε : Fin 2) :
    toEnd K t ε i = 𝟙 (K i) :=
  if_neg h

/-- The endomorphisms in the directions of the shapes and of the chains do not change the row. -/
theorem dropFunctor_map_toEnd (i : Fin (n + 1)) (ε : Fin 2) :
    (dropFunctor (n + 1) m).map (toEnd K (Fin.castAdd m i) ε) = 𝟙 _ :=
  funext fun j => toEnd_of_ne (fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega) ε

/-- The vertex at an end of a simplex. -/
def endOf (a : SimplexCategory) (ε : Fin 2) : (SSet.stdSimplex.{u}.obj a) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ a (if ε = 0 then Fin.last _ else 0))

/-- The vertices of an interval are its two ends. -/
theorem bijective_endOf {a : SimplexCategory} (ha : a = ⦋1⦌) :
    Function.Bijective (endOf.{u} a) := by
  subst ha
  have h : endOf.{u} ⦋1⦌ = SSet.stdSimplex.obj₀Equiv.symm ∘ Fin.revPerm := by
    funext ε
    fin_cases ε <;> exact SSet.stdSimplex.obj₀Equiv.injective rfl
  rw [h]
  exact SSet.stdSimplex.obj₀Equiv.symm.bijective.comp Fin.revPerm.bijective

/-- A constant map of simplices gives a constant map. -/
theorem stdSimplex_map_const (a : SimplexCategory) (k : Fin (a.len + 1)) :
    SSet.stdSimplex.{u}.map (SimplexCategory.const a a k) =
      SSet.const (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ a k)) := by
  ext
  rfl

/-- The endomorphism in the direction of the chains does not change the shape. -/
theorem initFunctor_map_toEnd (ε : Fin 2) : (initFunctor n).map ((takeFunctor (n + 1) m).map
    (toEnd K (Fin.castAdd m (Fin.last n)) ε)) = 𝟙 _ :=
  funext fun j => toEnd_of_ne (fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_last] at this
    omega) ε

/-- The restriction to an end of the chains is the projection followed by the inclusion of this
end. -/
theorem levelDomainMap_toEnd_chain (ε : Fin 2) :
    levelDomainMap.{u} (1 : ℕ) (toEnd K (Fin.castAdd m (Fin.last n)) ε) =
      fst _ _ ≫ inclAt _ (endOf _ ε) := by
  have e : SSet.stdSimplex.{u}.map ((takeFunctor (n + 1) m).map
      (toEnd K (Fin.castAdd m (Fin.last n)) ε) (Fin.last n)) = SSet.const (endOf _ ε) :=
    (congrArg SSet.stdSimplex.{u}.map (if_pos rfl)).trans (stdSimplex_map_const _ _)
  rw [levelDomainMap, e, initFunctor_map_toEnd, (NDelta.overFunctor.{u} n).map_id]
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- An end of the chains is fixed by the restriction to this end. -/
theorem inclAt_levelDomainMap_toEnd (ε : Fin 2) : inclAt _ (endOf _ ε) ≫ levelDomainMap.{u} (1 : ℕ)
    (toEnd K (Fin.castAdd m (Fin.last n)) ε) = inclAt _ (endOf _ ε) := by
  rw [levelDomainMap_toEnd_chain]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [inclAt, CartesianMonoidalCategory.lift_fst]
  exact Category.id_comp _

/-- The sides, in the directions before a given one, of the domain of the maps of four variables. -/
noncomputable abbrev sidesBefore (K : MultiSimplex (n + 1 + m)) (t : Fin (n + 1 + m)) :
    (levelDomain.{u} n m (1 : ℕ) K).Subcomplex :=
  ⨆ p : {i // i < t} × Fin 2,
    SSet.Subcomplex.range (levelDomainMap.{u} (1 : ℕ) (toEnd K p.1.1 p.2))

/-- The sides before a direction are those in one of the earlier directions. -/
theorem mem_sidesBefore {t : Fin (n + 1 + m)} {d : SimplexCategoryᵒᵖ}
    {z : (levelDomain.{u} n m (1 : ℕ) K).obj d} : z ∈ (sidesBefore K t).obj d ↔ ∃ i < t, ∃ ε,
      z ∈ (SSet.Subcomplex.range (levelDomainMap.{u} (1 : ℕ) (toEnd K i ε))).obj d :=
  ((Set.ext_iff.1 (Subfunctor.iSup_obj _ _) z).trans Set.mem_iUnion).trans
    ⟨fun ⟨p, hp⟩ => ⟨p.1.1, p.1.2, p.2, hp⟩, fun ⟨i, hi, ε, h⟩ => ⟨(⟨i, hi⟩, ε), h⟩⟩

end Shapes

section Algebras

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {K : MultiSimplex (n + 1 + m)}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (hι : IsAlgRowsEmbedding π ι)

include hπ hι

/-- In the direction of the chains of maps between algebras, cells extend from horns to simplices
with given source and target. -/
theorem hasCellLiftsAt_chain (hK : K (Fin.castAdd m (Fin.last n)) = ⦋1⦌) :
    HasCellLiftsAt (Y.obj (1 : ℕ)) K (Fin.castAdd m (Fin.last n)) := by
  intro N j g S hS hg hgc hSc
  obtain ⟨l₀⟩ := nonempty_horn.{u} j
  have hd {i : Fin (n + 1 + m)} (hi : i ≤ Fin.castAdd m (Fin.last n)) (ε : Fin 2) :
      IsIso ((dropFunctor (n + 1) m).map (toEnd K i ε)) := by
    obtain ⟨i, rfl⟩ : ∃ i', Fin.castAdd m i' = i := ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    rw [dropFunctor_map_toEnd]
    infer_instance
  let q : 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) ⟶ NFin.{u} := π.app _
  have : SSet.InnerFibration q := (hπ _).1.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  have hK' : (takeFunctor (n + 1) m).obj K (Fin.last n) = ⦋1⦌ := hK
  obtain ⟨e, he⟩ : ∃ e : Equiv (Fin 2) _, ∀ ε, e ε = endOf _ ε :=
    ⟨Equiv.ofBijective _ (bijective_endOf.{u} hK'), fun _ => rfl⟩
  obtain ⟨G, hGg, -, hGS, hGW⟩ := exists_extension hπ hι (r := q) (Category.comp_id _)
    (v := fst _ _ ≫ algCells n m K) (g := g)
    ((algHom_comp_proj hι g).trans (CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _).symm)
    (Category.comp_id _) (W := sidesBefore K (Fin.castAdd m (Fin.last n))) (fun d z hz l l' => by
      obtain ⟨i, hi, ε, hz⟩ := mem_sidesBefore.1 hz
      exact algHom_app_eq_of_comp_map (hd hi.le ε) ((hgc i hi ε).eq_const l₀) hz l l')
    (fun _ _ _ _ _ => rfl) (s := fun v => S (e.symm v)) (fun v => by
      obtain ⟨ε, rfl⟩ := e.surjective v
      rw [he]
      refine whiskerRight_comp_eq_of_comp_eq (inclAt_levelDomainMap_toEnd ε)
        (comp_algHom_eq_of_comp_map_eq (hd le_rfl ε) ?_)
      rw [← he, e.symm_apply_apply, Category.assoc, hS, hg])
    (fun v => congrArg (_ ≫ ·) (algHom_comp_proj hι _))
    (fun v d z hz l l' => by
      obtain ⟨i, hi, ε, hz⟩ := mem_sidesBefore.1 hz
      exact algHom_app_eq_of_comp_map (hd hi.le ε)
        ((hSc i hi (e.symm v) ε).eq_const (Λ[N + 1, j].ι.app _ l₀)) hz l l')
  refine ⟨G, hGg, fun ε => ?_, fun i hi ε => ?_⟩
  · have h := comp_map_eq_of_comp_algHom_eq hι (whiskerRight_comp_eq_of_comp_eq
      (levelDomainMap_toEnd_chain ε).symm (hGS (endOf _ ε)))
    rw [h, ← he, e.symm_apply_apply, hS]
  · rw [comp_map_eq_const hι (fun d z hz => hGW d z (mem_sidesBefore.2 ⟨i, hi, ε, hz⟩))
      Λ[N + 1, j].ι l₀ (hGg.symm ▸ (hgc i hi ε).eq_const l₀)]
    exact isConstantMap_const _

end Algebras

end ComparisonTheorems.TCPresentation
