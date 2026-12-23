import Canon.Bordism.Higher.Comparison.Witnesses.Induced
import Canon.Bordism.Higher.FieldTheory.Statements
import Canon.Bridge.Proofs.HigherBord.FieldTheory.EmbeddedModel
import Canon.Bridge.Proofs.HigherBord.Looped.Comparison
import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Existence
import Canon.Lemmas.HigherBord.InducedStructure
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# Proofs: a fully extended field theory restricts to an ordinary one

The ordinary bordism category is the homotopy category of bordisms cut along one direction, which
maps to the looping of bordisms cut along all directions.
-/

open CategoryTheory HigherCat Opposite Simplicial

namespace HigherBord

/-- A symmetric monoidal functor into the homotopy category of a symmetric monoidal Segal space
with its chosen structure, followed by a map of such spaces, is symmetric monoidal for every
structure read off the target. -/
theorem nonempty_braided_comp_hoCat_map {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    (hX : IsSymmetricMonoidal X) {F : C ⥤ hoCat (X.obj (1 : ℕ))}
    (hF : let _ := (hoSymmMonoidal hX).1
      let _ := (hoSymmMonoidal hX).2
      Nonempty F.Braided)
    [MonoidalCategory (hoCat (Y.obj (1 : ℕ)))] [SymmetricCategory (hoCat (Y.obj (1 : ℕ)))]
    (hY : Nonempty (InducedComparisons Y)) (Z : X ⟶ Y) :
    Nonempty (F ⋙ hoCat.map (Z.app (1 : ℕ))).Braided := by
  let _ := (hoSymmMonoidal hX).1
  let _ := (hoSymmMonoidal hX).2
  obtain ⟨bF⟩ := hF
  obtain ⟨bZ⟩ := InducedComparisons.nonempty_braided_map (hoSymmMonoidal_nonempty_comparisons hX)
    hX hY Z
  exact ⟨inferInstance⟩

/-- A symmetric monoidal functor between homotopy categories of symmetric monoidal Segal spaces
with their chosen structures is one for all structures read off them. -/
theorem nonempty_braided_of_hoSymmMonoidal {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    (hX : IsSymmetricMonoidal X) (hY : IsSymmetricMonoidal Y)
    {G : hoCat (X.obj (1 : ℕ)) ⥤ hoCat (Y.obj (1 : ℕ))}
    (hG : let _ := (hoSymmMonoidal hX).1
      let _ := (hoSymmMonoidal hX).2
      let _ := (hoSymmMonoidal hY).1
      let _ := (hoSymmMonoidal hY).2
      Nonempty G.Braided)
    [mX : MonoidalCategory (hoCat (X.obj (1 : ℕ)))] [sX : SymmetricCategory (hoCat (X.obj (1 : ℕ)))]
    (hsX : Nonempty (InducedComparisons X))
    [MonoidalCategory (hoCat (Y.obj (1 : ℕ)))] [SymmetricCategory (hoCat (Y.obj (1 : ℕ)))]
    (hsY : Nonempty (InducedComparisons Y)) : Nonempty G.Braided := by
  let mX₀ := (hoSymmMonoidal hX).1
  let sX₀ := (hoSymmMonoidal hX).2
  have h₁ := @InducedComparisons.nonempty_braided_map X X mX sX hsX hX mX₀ sX₀
    (hoSymmMonoidal_nonempty_comparisons hX) (𝟙 X)
  rw [NatTrans.id_app, hoCat.map_id] at h₁
  have h₂ := nonempty_braided_comp_hoCat_map hY (F := G) hG hsY (𝟙 Y)
  rw [NatTrans.id_app, hoCat.map_id] at h₂
  exact @HigherCat.Bridge.nonempty_braided_comp (hoCat (X.obj (1 : ℕ))) _ mX sX.toBraidedCategory
    (hoCat (X.obj (1 : ℕ))) _ mX₀ sX₀.toBraidedCategory (hoCat (Y.obj (1 : ℕ))) _ _ _ (𝟭 _)
    (G ⋙ 𝟭 _) h₁ h₂

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- There are bordism categories in one and in all directions, and the equivalence of closed
manifolds and bordisms with the homotopy category of the first, followed by the comparison with
the looping of the second and by a looped field theory, is an ordinary field theory, whose symmetric
monoidal structure is the one that the field theory induces.

Route: follows Calaque and Scheimbauer, Remark 10.2 with Corollary 7.7 and Section 8.3. The bordism
categories and their monoidal structures: `HigherBord.nonempty_bordGamma`,
`HigherBord.BordGamma.isSymmetricMonoidal_obj`, `HigherCat.IsSymmetricMonoidal.loopGamma` and
`HigherCat.hoSymmMonoidal_nonempty_comparisons`. The equivalence with the homotopy category of
bordisms in one direction: `HigherBord.exists_isBordismEquivalence`. The comparison with the
looping: `HigherBord.exists_isBordismComparison`; bordisms in one direction are held at height `0`
in the new directions and lifted to the looping, and a completion passes the functor on. It is the
functor of a morphism of symmetric monoidal categories, so it is symmetric monoidal
(`FurtherTheory.IsComparisonFunctor.nonempty_braided`), and
`HigherCat.InducedComparisons.nonempty_braided_map` carries symmetric monoidal functors from one
structure read off a Segal space to every other. A looped field theory induces exactly one symmetric
monoidal structure on homotopy categories: `HigherBord.existsUnique_isInducedStructure`, which rests
on `FurtherTheory.existsUnique_isInducedMonoidal`. Departures: of Theorem 7.4, by which
forgetting the new intervals is an equivalence, only this is used, that holding bordisms at height
`0` is an inverse on one side (`FurtherNotions.mk_heightLooping_comp_forgetIntervals`); on the looped
bordisms the comparison is the completion's functor because a cell is homotopic to its folding held
at height `0` (`HigherBord.PBordGamma.mixHomotopy`) and folding keeps fibres and slabs. -/
theorem exists_isBordismComparison_braided_proved (k : ℕ) :
    Nonempty (BordGamma (1 + k) (1 + 0)) ∧ Nonempty (BordGamma (1 + k) (1 + k)) ∧
    ∀ (A : BordGamma (1 + k) (1 + 0)) (a : (A.obj.obj (0 : ℕ)).Obj)
      (ha : ((A.incl.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + 0) 0) = a)
      (B : BordGamma (1 + k) (1 + k)) (b : (B.obj.obj (0 : ℕ)).Obj)
      (hb : ((B.incl.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + k) 0) = b),
      IsSymmetricMonoidal (loopGamma 0 A.obj a) ∧
      (∃ (_ : MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))))
          (_ : SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))),
        Nonempty (InducedComparisons (loopGamma 0 A.obj a))) ∧
      IsSymmetricMonoidal (loopGamma k B.obj b) ∧
      (∃ (_ : MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ))))
          (_ : SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))),
        Nonempty (InducedComparisons (loopGamma k B.obj b))) ∧
      ∃ (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))
        (G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤
          hoCat ((loopGamma k B.obj b).obj (1 : ℕ))),
        IsBordismEquivalence A ha E ∧ E.IsEquivalence ∧
        IsBordismComparison A ha B hb E G ∧
        (∀ [MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))]
            [SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))],
          Nonempty (InducedComparisons (loopGamma 0 A.obj a)) →
            Nonempty E.Braided ∧
            ∀ [MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))],
              Nonempty (InducedComparisons (loopGamma k B.obj b)) → Nonempty G.Braided) ∧
        ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + k)), IsSymmetricMonoidal C →
          (∀ m : SegalGamma, IsCompleteNFoldSegal (C.obj m)) →
          ∀ (Z : B.obj ⟶ C) (c : (C.obj (0 : ℕ)).Obj)
            (hc : ((Z.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = c),
            IsSymmetricMonoidal (loopGamma k C c) ∧
            (∃ (_ : MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ))))
                (_ : SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))),
              Nonempty (InducedComparisons (loopGamma k C c))) ∧
            ∀ [MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
                [MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))]
                (cB : InducedComparisons (loopGamma k B.obj b))
                (cC : InducedComparisons (loopGamma k C c)) [(E ⋙ G).Braided],
              ∃! s : (E ⋙ G ⋙ hoCat.map ((loopGammaMap k Z hc).app (1 : ℕ))).Braided,
                IsInducedStructure cB cC (loopGammaMap k Z hc) (E ⋙ G) s := by
  refine ⟨nonempty_bordGamma (Nat.le_add_right 1 k), nonempty_bordGamma le_rfl,
    fun A a ha B b hb => ?_⟩
  have hA := (A.isSymmetricMonoidal_obj (Nat.le_add_right 1 k)).loopGamma (k := 0) a
  have hB := (B.isSymmetricMonoidal_obj le_rfl).loopGamma (k := k) b
  have existence : ∀ {X : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)},
      IsSymmetricMonoidal X → ∃ (_ : MonoidalCategory (hoCat (X.obj (1 : ℕ))))
        (_ : SymmetricCategory (hoCat (X.obj (1 : ℕ)))), Nonempty (InducedComparisons X) :=
    fun hX => ⟨(hoSymmMonoidal hX).1, (hoSymmMonoidal hX).2,
      hoSymmMonoidal_nonempty_comparisons hX⟩
  obtain ⟨E, hE⟩ := exists_isBordismEquivalence A ha
  obtain ⟨G, hG⟩ := exists_isBordismComparison A ha B hb hE
  obtain ⟨_, hEe, hEb⟩ := hE.1
  obtain ⟨_, hs⟩ := hG.2.2
  have hGb : let _ := (hoSymmMonoidal hA).1
      let _ := (hoSymmMonoidal hA).2
      let _ := (hoSymmMonoidal hB).1
      let _ := (hoSymmMonoidal hB).2
      Nonempty G.Braided :=
    let _ := (hoSymmMonoidal hA).1
    let _ := (hoSymmMonoidal hA).2
    let _ := (hoSymmMonoidal hB).1
    let _ := (hoSymmMonoidal hB).2
    hs.nonempty_braided hA hB (hoSymmMonoidal_nonempty_comparisons hA)
      (hoSymmMonoidal_nonempty_comparisons hB)
  refine ⟨hA, existence hA, hB, existence hB, E, G, hE, hEe, hG.isBordismComparison,
    fun hsA => ⟨?_, fun hsB => nonempty_braided_of_hoSymmMonoidal hA hB hGb hsA hsB⟩,
    fun C hC _ Z c hc => ⟨hC.loopGamma (k := k) c, existence (hC.loopGamma (k := k) c),
      fun cB cC => existsUnique_isInducedStructure cB cC (loopGammaMap k Z hc) (E ⋙ G)⟩⟩
  have h := nonempty_braided_comp_hoCat_map hA hEb hsA (𝟙 (loopGamma 0 A.obj a))
  rw [NatTrans.id_app, hoCat.map_id] at h
  exact h

end HigherBord
