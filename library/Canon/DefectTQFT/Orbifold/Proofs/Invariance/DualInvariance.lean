/-
Moves join the decorated duals of a bordism, and its value depends on its class and its ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.NumberedDual
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.Transport
import Canon.DefectTQFT.Orbifold.Theory
import Canon.DefectTQFT.Proofs.PL.OrientedFull
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.DefectTQFT.Orbifold.MovesInvariance
import Canon.Lemmas.DefectTQFT.Orbifold.SideBordisms

/-!
# Independence of the triangulation

Duals of moves join the decorated duals of all triangulations of equivalent bordisms that extend
given triangulations of the ends: oriented moves lead from any of them to a full one in a normal
numbering of the ends, and any two such full ones are joined by oriented moves. So for an orbifold
datum and a decoration a defect theory gives one value to all these duals.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

* `DefectTQFT.BordismTriangulation.exists_transport`: equivalent bordisms.
* `DefectTQFT.OrbifoldDatum.moves_bordism_of_orientedMoves`: numberings joined by moves.
* `DefectTQFT.OrbifoldDatum.moves_bordism`: the decorated duals of equivalent bordisms.
* `DefectTQFT.OrbifoldDatum.map_bordism_eq`: the independence.
-/

open Finset Function Pachner CategoryTheory
open Canon.Stellar (baseFaces push)
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

universe u w

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {X Y : BordismB.ClosedOrientedManifold m}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- A triangulated bordism gives one of each equivalent bordism with the same decorated dual. -/
theorem BordismTriangulation.exists_transport {W W' : BordismB X Y}
    (h : BordismB.Hom.mk W = BordismB.Hom.mk W') {A : OrbifoldLabels D} (Δ : A.Decoration)
    (t : BordismTriangulation W τ₁ τ₂) :
    ∃ t' : BordismTriangulation W' τ₁ τ₂, (Δ.bordism t').toHom = (Δ.bordism t).toHom := by
  obtain ⟨ψ, hψ, ⟨ε₁, hε₁, hin⟩, ε₂, hε₂, hout⟩ := Quotient.exact h
  let t' := t.transport ψ hψ (fun p hp => hin p (lt_of_eq_of_lt hp hε₁))
    fun p hp => hout p (lt_of_eq_of_lt hp hε₂)
  have ec : (Δ.bordism t).complex = (Δ.bordism t').complex :=
    (Δ.bordism_complex t).trans (Eq.symm (Δ.bordism_complex t'))
  exact ⟨t', DefectBordism.toHom_eq_of_complex_eq ec
    (fun v _ => congrFun ((Δ.bordism_inMap t).trans (Eq.symm (Δ.bordism_inMap t'))) v)
    fun v _ => congrFun ((Δ.bordism_outMap t).trans (Eq.symm (Δ.bordism_outMap t'))) v⟩

namespace OrbifoldDatum

variable {k : Type w} [Field k] {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
  (O : OrbifoldDatum Z) (Δ : O.toOrbifoldLabels.Decoration) {W : BordismB X Y}

/-- If two triangulated bordisms, numbered alike on the ends, are joined by oriented moves, then
their decorated duals are joined by duals of moves. -/
theorem moves_bordism_of_orientedMoves (t t' : BordismTriangulation W τ₁ τ₂)
    (φ : Fin t.toTriangulation.numVertices ↪ ℕ) (φ' : Fin t'.toTriangulation.numVertices ↪ ℕ)
    (hin : φ ∘ t.inVertex = φ' ∘ t'.inVertex) (hout : φ ∘ t.outVertex = φ' ∘ t'.outVertex)
    (h₁ : StrictMono (φ ∘ t.inVertex)) (h₂ : StrictMono (φ ∘ t.outVertex))
    (h : Relation.ReflTransGen (OrientedMove (rename φ (insert ∅ t.endFaces)) (m + 1))
      (rename φ (baseFaces t.toTriangulation.complex),
        ⇑(push φ (signedTuples t.toTriangulation t.sign)))
      (rename φ' (baseFaces t'.toTriangulation.complex),
        ⇑(push φ' (signedTuples t'.toTriangulation t'.sign))))
    {σ σ' : Finset ℕ → ℤˣ}
    (hσ : ∀ g, Function.Injective g →
      univ.image g ∈ rename φ (baseFaces t.toTriangulation.complex) →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = push φ (signedTuples t.toTriangulation t.sign) g)
    (hσ' : ∀ g, Function.Injective g →
      univ.image g ∈ rename φ' (baseFaces t'.toTriangulation.complex) →
      ((natSign σ' (List.ofFn g) : ℤˣ) : ℤ) = push φ' (signedTuples t'.toTriangulation t'.sign) g)
    {V V' : DefectBordism (Δ.obj τ₁) (Δ.obj τ₂)}
    (hV : V.complex = O.toOrbifoldLabels.natDual 0 _ (t.isFilling φ).isFiniteComplex (natSign σ))
    (hV' : V'.complex =
      O.toOrbifoldLabels.natDual 0 _ (t'.isFilling φ').isFiniteComplex (natSign σ'))
    (hVi : V.inMap = numberedBarycentre (φ ∘ t.inVertex))
    (hVo : V.outMap = numberedBarycentre (φ ∘ t.outVertex))
    (hV'i : V'.inMap = numberedBarycentre (φ' ∘ t'.inVertex))
    (hV'o : V'.outMap = numberedBarycentre (φ' ∘ t'.outVertex)) :
    Relation.ReflTransGen O.toOrbifoldLabels.Move V.toHom V'.toHom := by
  refine O.moves_of_orientedMoves (i := V.inMap) (o := V.outMap) (t.isFilling φ)
    (t.isOrientation φ) (fun v hv => ?_) (fun v hv => ?_) (fun P α τ hP hα hbd hτ => ?_) h hσ hσ'
    (t'.isFilling φ').isFiniteComplex V V' hV hV' (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) ?_ ?_
  · rw [hVi, t.rename_endFaces_eq_union φ]
    exact Or.inl (OrbifoldLabels.equivBitIndices_numberedBarycentre_mem (Δ.obj_complex τ₁) _ hv)
  · rw [hVo, t.rename_endFaces_eq_union φ]
    exact Or.inr (OrbifoldLabels.equivBitIndices_numberedBarycentre_mem (Δ.obj_complex τ₂) _ hv)
  · obtain ⟨U, hUi, hUo, hU⟩ := O.exists_bordism_of_filling (Δ.obj_complex τ₁)
        (Δ.obj_complex τ₂) t φ h₁ h₂ hP hα hbd hτ
    exact ⟨U, hUi.trans hVi.symm, hUo.trans hVo.symm, hU⟩
  · rw [hV'i, hVi, hin]
    exact Set.eqOn_refl _ _
  · rw [hV'o, hVo, hout]
    exact Set.eqOn_refl _ _

/-- Every triangulated bordism has, in a normal numbering of the ends, a full one to whose decorated
dual duals of moves lead. -/
theorem exists_normal_bordism (τ : BordismTriangulation W τ₁ τ₂) :
    ∃ (t : BordismTriangulation W τ₁ τ₂) (φ : Fin t.toTriangulation.numVertices ↪ ℕ)
      (σ : Finset ℕ → ℤˣ) (V : DefectBordism (Δ.obj τ₁) (Δ.obj τ₂)),
      t.IsFull ∧ (∀ a, φ (t.inVertex a) = 2 * a) ∧ (∀ b, φ (t.outVertex b) = 2 * b + 1) ∧
      (∀ g, Function.Injective g →
        univ.image g ∈ rename φ (baseFaces t.toTriangulation.complex) →
        ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = push φ (signedTuples t.toTriangulation t.sign) g) ∧
      V.complex = O.toOrbifoldLabels.natDual 0 _ (t.isFilling φ).isFiniteComplex (natSign σ) ∧
      V.inMap = numberedBarycentre (φ ∘ t.inVertex) ∧
      V.outMap = numberedBarycentre (φ ∘ t.outVertex) ∧
      Relation.ReflTransGen O.toOrbifoldLabels.Move (Δ.bordism τ).toHom V.toHom := by
  classical
  obtain ⟨t, ψ, φ, f, hfull, hφi, hφo, hψi, hψo, hch, hf, hinj, hmono⟩ :=
    τ.exists_normalNumbering
  have e₁ : (Fin.valEmbedding : _ ↪ ℕ) ∘ τ.inVertex = ψ ∘ t.inVertex :=
    funext fun a => (hψi a).symm
  have e₂ : (Fin.valEmbedding : _ ↪ ℕ) ∘ τ.outVertex = ψ ∘ t.outVertex :=
    funext fun b => (hψo b).symm
  have h₁ : StrictMono (ψ ∘ t.inVertex) := e₁ ▸ Fin.val_strictMono.comp τ.strictMono_inVertex
  have h₂ : StrictMono (ψ ∘ t.outVertex) := e₂ ▸ Fin.val_strictMono.comp τ.strictMono_outVertex
  have g₁ : StrictMono (φ ∘ t.inVertex) := fun a b hab => by
    simp only [comp_apply, hφi]
    omega
  have g₂ : StrictMono (φ ∘ t.outVertex) := fun a b hab => by
    simp only [comp_apply, hφo]
    omega
  obtain ⟨σ₀, hσ₀⟩ := exists_natSign_push Fin.valEmbedding τ.sign
  obtain ⟨σψ, hσψ⟩ := exists_natSign_push ψ t.sign
  obtain ⟨σ, hσ⟩ := exists_natSign_push φ t.sign
  obtain ⟨U, hUi, hUo, hU⟩ := O.exists_bordism_of_filling (Δ.obj_complex τ₁)
    (Δ.obj_complex τ₂) t ψ h₁ h₂ (t.isFilling ψ)
    (t.isOrientation ψ) (fun _ => rfl) hσψ
  obtain ⟨V, hVi, hVo, hV⟩ := O.exists_bordism_of_filling (Δ.obj_complex τ₁)
    (Δ.obj_complex τ₂) t φ g₁ g₂ (t.isFilling φ)
    (t.isOrientation φ) (fun _ => rfl) hσ
  have hUV : U.toHom = V.toHom := by
    obtain ⟨hr, hmap⟩ := O.toOrbifoldLabels.natDual_numbering (c := 0) rfl ψ φ hf hinj hmono
      (t.isFilling ψ).isFiniteComplex (t.isFilling φ).isFiniteComplex hσψ hσ
    rw [← hU] at hr
    rw [← hV, ← hU] at hmap
    refine DefectBordism.toHom_eq_toHom_iff.2 <| DefectBordism.equivalent_iff_isoRelEnds.2 <|
      Prebordism.isoRelEnds_of_map (r := barycentreMap f) U.hasEnds hr hmap (fun v _ => ?_)
        fun v _ => ?_
    · change V.inMap v = barycentreMap f (U.inMap v)
      rw [hVi, hUi, barycentreMap_numberedBarycentre, ← comp_assoc, hf]
    · change V.outMap v = barycentreMap f (U.outMap v)
      rw [hVo, hUo, barycentreMap_numberedBarycentre, ← comp_assoc, hf]
  refine ⟨t, φ, σ, V, hfull, hφi, hφo, hσ, hV, hVi, hVo, hUV ▸
    O.moves_bordism_of_orientedMoves Δ τ t Fin.valEmbedding ψ e₁ e₂ (e₁ ▸ h₁) (e₂ ▸ h₂) hch
      hσ₀ hσψ ?_ hU ?_ ?_ hUi hUo⟩
  · exact (Δ.bordism_complex τ).trans
      (O.toOrbifoldLabels.dualComplex_extendSign_eq_natDual (c := 0) rfl τ.sign _ hσ₀)
  · rw [Δ.bordism_inMap, endBarycentre_eq]
    rfl
  · rw [Δ.bordism_outMap, endBarycentre_eq]
    rfl

/-- **Decorated duals of one bordism are joined by duals of moves**: so are those of all
triangulations of equivalent bordisms that extend the same triangulations of the ends. -/
theorem moves_bordism {W W' : BordismB X Y} (t : BordismTriangulation W τ₁ τ₂)
    (t' : BordismTriangulation W' τ₁ τ₂) (h : BordismB.Hom.mk W = BordismB.Hom.mk W') :
    Relation.ReflTransGen O.toOrbifoldLabels.Move (Δ.bordism t).toHom (Δ.bordism t').toHom := by
  obtain ⟨t'', ht''⟩ := t'.exists_transport h.symm Δ
  rw [← ht'']
  obtain ⟨a, φ, σ, V, hafull, hai, hao, hσ, hV, hVi, hVo, eV⟩ := O.exists_normal_bordism Δ t
  obtain ⟨b, φ', σ', V', hbfull, hbi, hbo, hσ', hV', hV'i, hV'o, eV'⟩ :=
    O.exists_normal_bordism Δ t''
  have hin : φ ∘ a.inVertex = φ' ∘ b.inVertex := funext fun x => (hai x).trans (hbi x).symm
  have hout : φ ∘ a.outVertex = φ' ∘ b.outVertex := funext fun x => (hao x).trans (hbo x).symm
  have : Std.Symm (O.toOrbifoldLabels.Move (M := Δ.obj τ₁) (N := Δ.obj τ₂)) :=
    ⟨fun _ _ h => h.symm⟩
  refine (eV.trans (O.moves_bordism_of_orientedMoves Δ a b φ φ' hin hout (fun x y hxy => ?_)
    (fun x y hxy => ?_) (hafull.orientedMoves hbfull φ φ' (congrFun hin) (congrFun hout)) hσ hσ'
    hV hV' hVi hVo hV'i hV'o)).trans (Relation.ReflTransGen.stdSymm.symm _ _ eV')
  · simp only [comp_apply, hai]
    omega
  · simp only [comp_apply, hao]
    omega

/-- **Independence of the triangulation**: the value on the decorated dual of a triangulated
bordism depends only on the class of the bordism and the triangulations of the ends. -/
theorem map_bordism_eq {W W' : BordismB X Y} (t : BordismTriangulation W τ₁ τ₂)
    (t' : BordismTriangulation W' τ₁ τ₂) (h : BordismB.Hom.mk W = BordismB.Hom.mk W') :
    Z.map (Δ.bordism t).toHom = Z.map (Δ.bordism t').toHom := by
  have hmoves := O.moves_bordism Δ t t' h
  generalize (Δ.bordism t').toHom = f at hmoves ⊢
  induction hmoves with
  | refl => rfl
  | tail _ h ih => exact ih.trans (O.map_eq_map_of_move h)

end OrbifoldDatum

end DefectTQFT

end
