/-
Naturally equivalent maps that send the attachment of discs to an action on the nose.
-/
import Canon.Lemmas.FactorizationHomology.AttachmentGauge
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate

/-!
# The action is reached on the nose

* `FactorizationHomology.exists_sendsAttachmentsTo`: a map that gives the action of `A` on `M`
  through a collar up to coherent isomorphisms is naturally equivalent over pointed finite sets
  to one that gives it on the nose.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat
open CategoryTheory.MonoidalCategory.MonoidalRightAction (curriedAction)

noncomputable section

namespace FactorizationHomology

open OperadicNerve (edge)
open PrTensor PrTensor.PrOp.Fam Bridge

namespace Mfld2Op

variable {X Y X' Y' : OperadicNerve.Fam (Surface.forget.{w+1} false)
  (Surface.continuous_comp.{w+1} false)}

/-- The index map of a morphism as a list: the number of members of the end and the images of
the members of the origin. -/
def indexList (f : X ⟶ Y) : ℕ × List (Option ℕ) :=
  (Y.1, List.ofFn fun i => (OperadicNerve.Fam.Hom.index f i).map Fin.val)

/-- Equal edges have equal index lists. -/
theorem indexList_eq_of_edge_eq {f : X ⟶ Y} {g : X' ⟶ Y'} (e : edge f = edge g) :
    indexList f = indexList g := by
  obtain ⟨hX, hY⟩ := CellMap.edge_eq_iff (e := edgeOf f) (e' := edgeOf g) e
  obtain rfl := OperadicNerve.vertex_injective hX
  obtain rfl := OperadicNerve.vertex_injective hY
  rw [OperadicNerve.edge_injective e]

/-- The composition structure of two morphisms and a path. -/
def compStructOf {Z : OperadicNerve.Fam (Surface.forget.{w+1} false)
      (Surface.continuous_comp.{w+1} false)} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) : SSet.Edge.CompStruct (edgeOf f) (edgeOf g) (edgeOf h) :=
  SSet.Edge.CompStruct.mk (OperadicNerve.triangle f g γ) (OperadicNerve.δ_two_triangle ..)
    (OperadicNerve.δ_zero_triangle ..) (OperadicNerve.δ_one_triangle ..)

end Mfld2Op

variable {k : Type w} [CommRing k]

theorem inv_hcomp {X Y Z : PrOp.Fam.{w} k} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (a : f ⟶ f')
    (b : g ⟶ g') :
    Groupoid.inv (hcomp a b) = hcomp (Groupoid.inv a) (Groupoid.inv b) := by
  rw [← cancel_epi (hcomp a b), Groupoid.comp_inv, ← hcomp_comp, Groupoid.comp_inv,
    Groupoid.comp_inv, hcomp_id]

theorem conjCell_one {X Y Z : PrOp.Fam.{w} k} {p p' : X ⟶ Y} {q q' : Y ⟶ Z} {h : X ⟶ Z}
    (φ : p' ⟶ p) (ψ : q' ⟶ q) (a : h ⟶ p ≫ q) :
    conjCell φ ψ (𝟙 h) a = a ≫ Groupoid.inv (hcomp φ ψ) := by
  rw [conjCell, inv_hcomp, Category.id_comp]

theorem conjCell_self {X Y Z : PrOp.Fam.{w} k} {p : X ⟶ Y} {q : Y ⟶ Z} {h : X ⟶ Z}
    (a : h ⟶ p ≫ q) : conjCell (𝟙 p) (𝟙 q) (𝟙 h) a = a := by
  rw [conjCell_one, hcomp_id, Groupoid.inv_eq_inv]
  simp

section Groupoid

variable {𝒞 : Type*} [Groupoid 𝒞] {x y t u v : 𝒞}

theorem move_comparison {q : x ⟶ y} {a₁ : x ⟶ t} {a₂ : y ⟶ u} {t' u' : 𝒞} {H₁ : t' ⟶ t}
    {c : t' ⟶ u'} {H₂ : u' ⟶ u} (hq : q ≫ a₂ = a₁ ≫ Groupoid.inv H₁ ≫ c ≫ H₂) :
    q ≫ a₂ ≫ Groupoid.inv H₂ = (a₁ ≫ Groupoid.inv H₁) ≫ c := by
  rw [← Category.assoc, hq]
  simp [Groupoid.inv_eq_inv]

theorem move_composite {q : x ⟶ y} {a : y ⟶ u} {u' : 𝒞} {c : x ⟶ u'} {H : u' ⟶ u}
    (hq : q ≫ a = c ≫ H) : q ≫ a ≫ Groupoid.inv H = c := by
  rw [← Category.assoc, hq]
  simp [Groupoid.inv_eq_inv]

theorem gauge_first {a : x ⟶ y} (H : t ⟶ y) : (H ≫ Groupoid.inv a) ≫ a ≫ Groupoid.inv H = 𝟙 t := by
  simp [Groupoid.inv_eq_inv]

theorem gauge_second {a : x ⟶ y} {a' : x ⟶ u} {H : t ⟶ y} {e : t ⟶ v} {H' : v ⟶ u}
    (hb : a ≫ Groupoid.inv H ≫ e = a' ≫ Groupoid.inv H') :
    (H ≫ Groupoid.inv a) ≫ a' ≫ Groupoid.inv H' = e := by
  rw [← hb]
  simp [Groupoid.inv_eq_inv]

end Groupoid

/-- **The normalisation is reached.**  Let `𝔽` send the standard morphisms next to `S` along the
collar `c` to morphisms isomorphic to the functors of the action of `A` on `M`, so that, read
through these isomorphisms, the two straight isotopies go to the associator and to the inverse
of the unitor and forgetting `S` commutes with multiplying the two discs.  Then a map naturally
equivalent to `𝔽` over pointed sets sends the attachments to the action on the nose.  The
attaching embedding is asked to be a morphism other than the multiplication of two discs, as it
is when `S` is not the plane. -/
theorem exists_sendsAttachmentsTo (𝔽 : (Mfld2Op.{w+1} false).1 ⟶ PrOp.{w} k)
    {S : Surface.{w+1} false} {c : Surface.plane.{w+1} false ⟶ S}
    (hc : Surface.IsProperAtEnd c) (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier]
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k (uncurry₂ (curriedAction A.carrier M.carrier).flip))
    (hne : edge (Mfld2Op.attachHom c hc) ≠ edge Disk2Op.mulMap.toHom)
    {fT fL : triple M A A ⟶ pair M A} {fA : pair M A ⟶ single M} {fU : single M ⟶ pair M A}
    {fP : pair M A ⟶ single A} {fF : triple M A A ⟶ pair A A} {fm : pair A A ⟶ single A}
    (eT : 𝔽.app _ (edge (Mfld2Op.attachMulHom S)) = PrOp.edge fT)
    (eL : 𝔽.app _ (edge (Mfld2Op.attachLeftHom c hc)) = PrOp.edge fL)
    (eA : 𝔽.app _ (edge (Mfld2Op.attachHom c hc)) = PrOp.edge fA)
    (eU : 𝔽.app _ (edge (Mfld2Op.besideDiskHom S)) = PrOp.edge fU)
    (eP : 𝔽.app _ (edge (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) = PrOp.edge fP)
    (eF : 𝔽.app _ (edge (Mfld2Op.forgetFirstHom S)) = PrOp.edge fF)
    (em : 𝔽.app _ (edge Disk2Op.mulMap.toHom) = PrOp.edge fm)
    (φT : actionTensorHom A M hA ⟶ fT) (φL : actionLeftHom A M hM ⟶ fL)
    (ψ : PrOp.Fam.actionHom A M hM ⟶ fA) (φU : actionUnitHom A M ⟶ fU)
    (π : Hom.proj (pair M A) 1 ⟶ fP) (φF : Hom.tripleSndThd M A A ⟶ fF)
    (μ : PrOp.Fam.tensorHom A hA ⟶ fm)
    (hassoc : PrOp.IsComparisonCell
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachMulHom S) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachLeftHom c hc) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachAssocPath c hc))) fT fA fL fA
      (Groupoid.inv (hcomp φT ψ) ≫ actionAssocCell A M hA hM ≫ hcomp φL ψ))
    (hunit : PrOp.IsCompositeCell
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.besideDiskHom S) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachUnitPath c hc))) fU fA
      (Groupoid.inv (actionUnitCell A M hM) ≫ hcomp φU ψ))
    (hbeside : ∀ {h : triple M A A ⟶ single A} (a : h ⟶ fT ≫ fP) (a' : h ⟶ fF ≫ fm),
      𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachMulHom S)
        (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1) (Path.refl _)) =
          PrOp.triangle fT fP a →
      𝔽.app _ (OperadicNerve.triangle (Mfld2Op.forgetFirstHom S) Disk2Op.mulMap.toHom
        (Path.refl _)) = PrOp.triangle fF fm a' →
      a ≫ Groupoid.inv (hcomp φT π) ≫ eqToHom (actionTensorHom_comp_proj hA) =
        a' ≫ Groupoid.inv (hcomp φF μ)) :
    ∃ 𝔽', AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽' ∧
      SendsAttachmentsTo 𝔽' c A M := by
  let eC := Mfld2Op.attachMulHom S ≫ OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1
  let t := Mfld2Op.compStructOf (Mfld2Op.attachMulHom S)
    (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1) (Path.refl _)
  let t' := Mfld2Op.compStructOf (Mfld2Op.forgetFirstHom S) Disk2Op.mulMap.toHom (Path.refl _)
  obtain ⟨h, a, ht, he⟩ := CellMap.exists_app_triangle 𝔽 t eT eP
  obtain ⟨h', a', ht', he'⟩ := CellMap.exists_app_triangle 𝔽 t' eF em
  obtain rfl : h = h' := PrOp.edge_injective (he.symm.trans
    ((congrArg (fun f => 𝔽.app _ (edge f)) (Mfld2Op.attachMulHom_comp_forget S)).trans he'))
  let η : actionTensorHom A M hA ≫ Hom.proj (pair M A) 1 ⟶ h := hcomp φT π ≫ Groupoid.inv a
  let p : Fin 8 → (Mfld2Op.{w+1} false).1 _⦋1⦌ × Side.{w} k :=
    ![(edge (Mfld2Op.attachMulHom S), ⟨_, _, fT, _, φT⟩),
      (edge (Mfld2Op.attachLeftHom c hc), ⟨_, _, fL, _, φL⟩),
      (edge (Mfld2Op.attachHom c hc), ⟨_, _, fA, _, ψ⟩),
      (edge (Mfld2Op.besideDiskHom S), ⟨_, _, fU, _, φU⟩),
      (edge (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1), ⟨_, _, fP, _, π⟩),
      (edge (Mfld2Op.forgetFirstHom S), ⟨_, _, fF, _, φF⟩),
      (edge Disk2Op.mulMap.toHom, ⟨_, _, fm, _, μ⟩),
      (edge eC, ⟨_, _, h, _, η⟩)]
  let L : Fin 8 → ℕ × List (Option ℕ) :=
    ![(2, [some 0, some 1, some 1]), (2, [some 0, some 0, some 1]), (1, [some 0, some 0]),
      (2, [some 0]), (1, [none, some 0]), (2, [none, some 0, some 1]), (1, [some 0, some 0]),
      (1, [none, some 0, some 0])]
  have hL : ∀ i {X Y} (f : X ⟶ Y), (p i).1 = edge f → Mfld2Op.indexList f = L i := by
    intro i X Y f hf
    fin_cases i <;> exact (Mfld2Op.indexList_eq_of_edge_eq hf).symm
  have hP : CellMap.IsReplacementSet 𝔽 (Set.range p) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
      have hij : L i = L j := by
        fin_cases j <;> exact (hL i _ e).symm.trans (hL _ _ rfl)
      rcases (by decide : ∀ i j : Fin 8, L i = L j → i = j ∨ i = 2 ∧ j = 6 ∨ i = 6 ∧ j = 2)
        i j hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd e hne
      · exact absurd e.symm hne
    · rintro _ ⟨i, rfl⟩ x e
      obtain ⟨X, rfl⟩ : ∃ X, OperadicNerve.vertex X = x := ⟨_, OperadicNerve.vertex_family x⟩
      have e' := hL i _ (e.trans (OperadicNerve.σ_zero_vertex X))
      have h₁ : (L i).2.length = (L i).1 := by
        rw [← e']
        exact List.length_ofFn
      exact (by decide : ∀ i : Fin 8, (L i).2.length ≠ (L i).1) i h₁
  obtain ⟨𝔽', side, hnat, hS, hS₀, htri⟩ := CellMap.exists_replaced hP
  -- the composites of the attachments and the identity of `S` keep their morphisms
  have keep : ∀ {X : OperadicNerve.Fam (Surface.forget.{w+1} false)
      (Surface.continuous_comp.{w+1} false)} (f : X ⟶ Mfld2Op.single S)
      {P : PrOp.Fam.{w} k} {q : P ⟶ PrOp.Fam.single M},
      Mfld2Op.indexList f ∈ [(1, [some 0, some 0, some 0]), (1, [some 0])] →
      𝔽.app _ (edge f) = PrOp.edge q →
      side (Mfld2Op.edgeOf f) = ⟨P, PrOp.Fam.single M, q, q, 𝟙 q⟩ := fun {X} f P q hf hq =>
    hS₀ (Mfld2Op.edgeOf f) q hq (by
      rintro _ ⟨i, rfl⟩ e
      rw [hL i f e] at hf
      exact (by decide : ∀ i : Fin 8, L i ∉ [(1, [some 0, some 0, some 0]), (1, [some 0])]) i hf)
  refine ⟨𝔽', hnat, hc, ⟨hA, hM, ?_, ?_⟩, hA, ?_, ?_⟩
  · obtain ⟨h₁, a₁, hT, h₂, a₂, q, hL, hH, hq⟩ := hassoc
    have d₁ := (congrArg (𝔽.app _) (OperadicNerve.δ_one_triangle _ _ _).symm).trans
      ((SSet.δ_naturality_apply 𝔽 1 _).trans ((congrArg ((PrOp.{w} k).δ 1) hT).trans
        (PrOp.δ_one_triangle _ _ _)))
    have d₂ := (congrArg (𝔽.app _) (OperadicNerve.δ_one_triangle _ _ _).symm).trans
      ((SSet.δ_naturality_apply 𝔽 1 _).trans ((congrArg ((PrOp.{w} k).δ 1) hL).trans
        (PrOp.δ_one_triangle _ _ _)))
    have d₀ := (congrArg (𝔽.app _) (OperadicNerve.δ_zero_homotopy _).symm).trans
      ((SSet.δ_naturality_apply 𝔽 0 _).trans ((congrArg ((PrOp.{w} k).δ 0) hH).trans
        (PrOp.δ_zero_triangle _ _ _)))
    have k₁ := keep _ (List.mem_cons_self ..) d₁
    have k₂ := keep _ (List.mem_cons_self ..) d₂
    have k₀ := keep _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) d₀
    let γ := (Mfld2Op.attachAssocPath c hc).cast rfl
      (Category.comp_id (Mfld2Op.attachTwiceHom c hc))
    have k₂' : side (Mfld2Op.edgeOf (Mfld2Op.attachTwiceHom c hc)) =
        ⟨_, _, h₂, h₂, 𝟙 h₂⟩ := k₂
    have hγ : OperadicNerve.homotopy (Mfld2Op.attachAssocPath c hc) =
        OperadicNerve.triangle (Mfld2Op.attachTwiceHom c hc) (𝟙 (Mfld2Op.single S)) γ := rfl
    rw [hγ] at hH
    have h₃ := htri (Mfld2Op.compStructOf (Mfld2Op.attachTwiceHom c hc)
      (𝟙 (Mfld2Op.single S)) γ) (p := h₂) (q := 𝟙 (PrOp.Fam.single M)) (𝟙 h₂) (𝟙 (𝟙 (PrOp.Fam.single M)))
      (𝟙 h₁) q hH k₂' k₀ k₁
    refine ⟨h₁, conjCell φT ψ (𝟙 h₁) a₁,
      htri (Mfld2Op.compStructOf _ _ (Path.refl _)) φT ψ (𝟙 h₁) a₁ hT (hS _ _ ⟨0, rfl⟩)
        (hS _ _ ⟨2, rfl⟩) k₁,
      h₂, conjCell φL ψ (𝟙 h₂) a₂, q,
      htri (Mfld2Op.compStructOf _ _ (Path.refl _)) φL ψ (𝟙 h₂) a₂ hL (hS _ _ ⟨1, rfl⟩)
        (hS _ _ ⟨2, rfl⟩) k₂,
      h₃.trans
        (congrArg (PrOp.triangle h₂ (𝟙 _)) ?_), ?_⟩
    · exact conjCell_self _
    · exact (congrArg (q ≫ ·) (conjCell_one φL ψ a₂)).trans ((move_comparison hq).trans
        (congrArg (· ≫ actionAssocCell A M hA hM) (conjCell_one φT ψ a₁)).symm)
  · obtain ⟨h₂, a₂, q, hU, hH, hq⟩ := hunit
    have d₂ := (congrArg (𝔽.app _) (OperadicNerve.δ_one_triangle _ _ _).symm).trans
      ((SSet.δ_naturality_apply 𝔽 1 _).trans ((congrArg ((PrOp.{w} k).δ 1) hU).trans
        (PrOp.δ_one_triangle _ _ _)))
    have d₀ := (congrArg (𝔽.app _) (OperadicNerve.δ_zero_homotopy _).symm).trans
      ((SSet.δ_naturality_apply 𝔽 0 _).trans ((congrArg ((PrOp.{w} k).δ 0) hH).trans
        (PrOp.δ_zero_triangle _ _ _)))
    have d₁ := (congrArg (𝔽.app _) (OperadicNerve.δ_one_homotopy _).symm).trans
      ((SSet.δ_naturality_apply 𝔽 1 _).trans ((congrArg ((PrOp.{w} k).δ 1) hH).trans
        (PrOp.δ_one_triangle _ _ _)))
    have k₂ := keep _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) d₂
    have k₀ := keep _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) d₀
    have k₁ := keep _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) d₁
    let γ := (Mfld2Op.attachUnitPath c hc).cast rfl
      (Category.comp_id (Mfld2Op.besideDiskHom S ≫ Mfld2Op.attachHom c hc))
    have h₃ := htri (Mfld2Op.compStructOf (Mfld2Op.besideDiskHom S ≫ Mfld2Op.attachHom c hc)
      (𝟙 (Mfld2Op.single S)) γ) (p := h₂) (q := 𝟙 (PrOp.Fam.single M)) (𝟙 h₂) (𝟙 (𝟙 (PrOp.Fam.single M)))
      (𝟙 (𝟙 (PrOp.Fam.single M))) q hH k₂ k₀ k₁
    refine ⟨h₂, conjCell φU ψ (𝟙 h₂) a₂, q,
      htri (Mfld2Op.compStructOf _ _ (Path.refl _)) φU ψ (𝟙 h₂) a₂ hU (hS _ _ ⟨3, rfl⟩)
        (hS _ _ ⟨2, rfl⟩) k₂,
      h₃.trans
        (congrArg (PrOp.triangle h₂ (𝟙 _)) ?_), ?_⟩
    · exact conjCell_self _
    · exact (congrArg (q ≫ ·) (conjCell_one φU ψ a₂)).trans (move_composite hq)
  · refine (htri t φT π η a ht (hS _ _ ⟨0, rfl⟩) (hS _ _ ⟨4, rfl⟩) (hS _ _ ⟨7, rfl⟩)).trans
      (congrArg (PrOp.triangle _ _) ?_)
    exact (congrArg (fun x => η ≫ a ≫ x) (inv_hcomp φT π).symm).trans (gauge_first _)
  · refine (htri t' φF μ η a' ht' (hS _ _ ⟨5, rfl⟩) (hS _ _ ⟨6, rfl⟩)
      (hS _ _ ⟨7, Prod.ext (congrArg edge (Mfld2Op.attachMulHom_comp_forget S)) rfl⟩)).trans
      ((congrArg (PrOp.triangle _ _) ?_).trans (triangle_transport (actionTensorHom_comp_proj hA)))
    exact (congrArg (fun x => η ≫ a' ≫ x) (inv_hcomp φF μ).symm).trans
      (gauge_second (hbeside a a' ht ht'))

end FactorizationHomology

end
