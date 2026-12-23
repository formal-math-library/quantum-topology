import Canon.Bridge.Proofs.Export.Invariant.SeifertColourSum
import Canon.Bridge.Proofs.Export.Invariant.SplitSetting
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Bridge.Proofs.WRT.StarSurgery.LinkingForm

/-!
# The Seifert model

For a modular category with a finite splitting family, over any field, the weighted sum over the
colourings of the strands of the traces of the braid of the Seifert model on the cuts of the
tensor power of the direct sum of the family is the sum over the colour of the centre of the
products of the values of the chains and the handles.

## Main results

* `Export.toPerm_seifertWord`: the braid of the model is pure.
* `Export.sum_ribbonTrace_seifertWord`: the weighted sum.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Canon (seifertStrands seifertFraming)
open Canon.BraidLine (piecesWord seifertPieces)
open ReshetikhinTuraev (braidClosureValue.tensorPowMap)

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Export

/-- The word of the Seifert model, its first letter acting last. -/
def seifertWord (cs : List (List ℤ)) (h : ℕ) :
    List (Fin (seifertStrands cs h - 1) × Bool) :=
  (Canon.CableFormula.toWord (seifertStrands cs h) (piecesWord 0 (seifertPieces cs h))).reverse

/-- The letters of the word are those of the model, read backwards. -/
theorem natLetters_seifertWord (cs : List (List ℤ)) (h : ℕ) :
    Canon.CableFormula.natLetters (seifertWord cs h).reverse =
      piecesWord 0 (seifertPieces cs h) := by
  rw [seifertWord, List.reverse_reverse]
  refine Canon.CableFormula.natLetters_toWord fun a ha => ?_
  have := Canon.BraidLine.mem_piecesWord (fun p hp => Canon.BraidLine.mem_seifertPieces hp) ha
  rw [seifertPieces, List.flatMap_append, List.length_append, List.flatMap_map,
    List.flatMap_id'] at this
  simp [seifertStrands, List.flatMap_def, List.map_replicate, List.sum_replicate] at this ⊢
  omega

open Canon.BraidGroup in
/-- The braid of the Seifert model is pure. -/
theorem toPerm_seifertWord (cs : List (List ℤ)) (h : ℕ) :
    toPerm (ofWord (seifertWord cs h)) = 1 := by
  have hn : cs.flatten.length + 2 * h < seifertStrands cs h := by
    simp only [seifertStrands]; omega
  have hw : ofWord (seifertWord cs h) =
      letterProd (seifertStrands cs h) (piecesWord 0 (seifertPieces cs h)).reverse := by
    rw [← ofWord_toWord]
    simp [seifertWord, Canon.CableFormula.toWord, List.filterMap_reverse]
  rw [hw, letterProd_piecesWord_seifertPieces cs h hn, map_mul]
  set N := seifertStrands cs h
  have hband : ∀ s t, s < t → t < N → toPerm (natBand N s t ^ 2) = 1 := fun s t hs ht => by
    obtain ⟨a, ha, -⟩ := WRT.exists_isBand_natBand_sq (n := N) hs ht
    exact ha ▸ a.2
  have hchain : ∀ (l : List (List ℤ)) (o : ℕ), o + l.flatten.length < N →
      toPerm (chainsBraid N l o) = 1 := by
    intro l
    induction l with
    | nil => intro o _; exact map_one _
    | cons c l ih =>
      intro o ho
      simp only [List.flatten_cons, List.length_append] at ho
      rw [chainsBraid, map_mul, ih _ (by omega), mul_one, chainBraid, map_list_prod]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have := List.mem_range.1 hj
      refine hband _ _ ?_ (by omega)
      split_ifs <;> omega
  have hhandle : ∀ m o, o + 2 * m < N → toPerm (handlesBraid N m o) = 1 := by
    intro m
    induction m with
    | zero => intro o _; exact map_one _
    | succ m ih =>
      intro o ho
      simp only [handlesBraid, map_mul, map_inv, hband 0 (o + 1) (by omega) (by omega),
        hband 0 (o + 2) (by omega) (by omega), ih (o + 2) (by omega), inv_one, mul_one]
  rw [hchain cs 0 (by omega), hhandle h _ hn, one_mul]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The weighted sum over the colourings of the Seifert model** in a modular category with a
finite splitting family `J`, the function `G` giving the values of the chains. -/
theorem sum_ribbonTrace_seifertWord (hmod : TensorCat.IsModular k θ) {ι : Type*} [Fintype ι]
    {J : ι → C} [HasBiproduct J] (hJ : CategoryTheory.IsSplittingFamily k J) (τ : ι → k)
    (G : List ℤ → ι → k) (hnil : ∀ b, G [] b = TensorCat.ribbonScalarDim k θ (J b))
    (hcons : ∀ c cs b, G (c :: cs) b =
      ∑ a, τ a ^ c * TensorCat.endScalar k (TensorCat.sPairing θ (J b) (J a)) * G cs a)
    (cs : List (List ℤ)) (h : ℕ) :
    ∑ g : Fin (seifertStrands cs h) → ι,
        (∏ p, TensorCat.ribbonScalarDim k θ (J (g p)) * τ (g p) ^ seifertFraming cs p) *
          TensorCat.endScalar k (TensorCat.ribbonTrace θ
            (braidClosureValue.tensorPowMap (seifertStrands cs h)
                (fun p => biproduct.π J (g p) ≫ biproduct.ι J (g p)) ≫
              (BraidRep.rep (⨁ J) (seifertStrands cs h) (Braid.BraidGroup.mk (seifertStrands cs h)
                (FreeGroup.mk (seifertWord cs h)))).hom)) =
      ∑ b, TensorCat.ribbonScalarDim k θ (J b) ^ 2 *
        ((∑ a, TensorCat.ribbonScalarDim k θ (J a) ^ 2) /
          TensorCat.ribbonScalarDim k θ (J b)) ^ (2 * h) *
        (cs.map fun c => G c b / TensorCat.ribbonScalarDim k θ (J b)).prod := by
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have := fun s => hasScalarEnd_rep_of_isSplittingFamily hJ s
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have hqd : ∀ X : C, TensorCat.ribbonScalarDim k θ X = Canon.qdim k X := fun X =>
    (TensorCat.qdim_eq_ribbonScalarDim k hmod.1.2 X).symm
  have hhopf : ∀ X Y : C, TensorCat.endScalar k (TensorCat.sPairing θ X Y) =
      Canon.hopfLinkScalar k X Y := fun X Y =>
    (TensorCat.otherHopfLinkScalar_eq k hmod.1.2 X Y).symm
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  simp only [hqd, hhopf] at hnil hcons ⊢
  rw [← sum_lineTrace_seifertPieces (isSplittingFamily_toOther hJ) τ G hnil hcons cs h]
  refine Finset.sum_congr rfl fun g _ => congrArg (_ * ·) ?_
  have hN : seifertStrands cs h ≠ 0 := by simp [seifertStrands]
  have htop := Canon.BraidLine.top_piecesWord_seifertPieces cs h g
  have hperm := toPerm_seifertWord cs h
  rw [← natLetters_seifertWord cs h] at htop ⊢
  revert g htop hperm
  generalize seifertWord cs h = w
  revert w
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [hn]
  intro w g _ htop hperm
  obtain ⟨Ψ, hΨ⟩ := ReshetikhinTuraev.exists_componentEquiv w (id : Fin (n + 1) → Fin (n + 1))
    Function.surjective_id fun p q => by
      rw [← Braid.track_perm_eq_strandPerm, Canon.BraidWord.track, Equiv.Perm.sameCycle_inv, hperm]
      simp
  have hcol : ∀ p, g (Ψ (ReshetikhinTuraev.Component.mk w p)) = g p := fun p =>
    congrArg g (hΨ p)
  rw [← endScalar_colouredTrace_eq_lineTrace J w (g ∘ Ψ) g hcol htop, htw,
    ReshetikhinTuraev.braidClosureValue.colouredTrace]
  exact (congrArg (fun f => TensorCat.endScalar k (TensorCat.ribbonTrace θ
    (braidClosureValue.tensorPowMap _ f ≫ _))) (funext fun p =>
      congrArg (fun i => biproduct.π J i ≫ biproduct.ι J i) (hcol p))).symm

end Export

end
