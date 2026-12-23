/-
Structure morphisms before pictured morphisms.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Normal
import Canon.Lemmas.DefectTQFT.Bord.Renaming

/-!
# Structure morphisms rename places

A bordism read on a renamed incoming end is a bordism, represents the renaming followed by the
morphism, and is pictured with the renamed places. The associator and the unitors are renamings,
and on places of disjoint unions they rebracket and drop the empty summand.

## Main results

* `DefectTQFT.IsNormal.rename`.
* `DefectTQFT.IsNormal.associator`,
  `DefectTQFT.IsNormal.leftUnitor`, `DefectTQFT.IsNormal.leftUnitor_inv`,
  `DefectTQFT.IsNormal.rightUnitor`, `DefectTQFT.IsNormal.rightUnitor_inv`,
  `DefectTQFT.IsNormal.braiding`, `DefectTQFT.IsNormal.tensorμ`.
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex Prebordism

variable {D : DefectData.{u} 3} {M M' N P Q S : DefectObj D}

namespace Prebordism

/-- A decorated bordism read on a renamed incoming end is decorated. -/
theorem IsDecorated.twistIn {W : Prebordism M' N} (hW : W.IsDecorated) {f : ℕ → ℕ}
    (hf : Set.InjOn f M.complex.vertices) (hM : M'.complex = M.complex.map f) :
    (W.twistIn M f).IsDecorated := by
  set inv := Function.invFunOn f M.complex.vertices
  have hvert : M'.complex.vertices = f '' M.complex.vertices := by rw [hM, vertices_map hf]
  have hinj : Set.InjOn inv M'.complex.vertices := by
    rw [hvert]
    exact Function.invFunOn_injOn_image f _
  have hback : M'.complex.map inv = M.complex := by
    rw [hM, map_map hf (hvert ▸ hinj), map_congr (g := id) (fun v hv => ?_)
      ((hvert ▸ hinj).comp hf (mapsTo_image _ _)), map_id]
    exact hf.leftInvOn_invFunOn hv
  refine { toHasEnds := hW.toHasEnds.twistIn hf hM
           isModelled := fun v hv hi ho => hW.isModelled v hv (fun ⟨w, hw, e⟩ => ?_) ho
           cone_in := fun v hv => ?_
           cone_out := hW.cone_out }
  · obtain ⟨x, hx, rfl⟩ := hvert ▸ hw
    exact hi ⟨x, hx, e⟩
  · have hfv : f v ∈ M'.complex.vertices := hvert ▸ mem_image_of_mem f hv
    have h := (hW.cone_in (f v) hfv).transport hinj hfv
      (Set.injOn_id (W.complex.link (W.inMap (f v))).vertices)
      (m' := fun w => W.inMap (f w))
      fun w hw => by
        obtain ⟨x, hx, rfl⟩ := hvert ▸ hw
        simp only [inv, hf.leftInvOn_invFunOn hx, id_eq]
    rw [map_id, hback, show inv (f v) = v from hf.leftInvOn_invFunOn hv] at h
    exact h

end Prebordism

/-- The bordism read on a renamed incoming end. -/
theorem DefectBordism.exists_twistIn (W : DefectBordism M' N) {f : ℕ → ℕ}
    (hf : Set.InjOn f M.complex.vertices) (hM : M'.complex = M.complex.map f) :
    ∃ V : DefectBordism M N, V.toPrebordism = W.toPrebordism.twistIn M f ∧
      V.toHom = DefectObj.renameHom f hf hM ≫ W.toHom := by
  have h := W.isDecorated.twistIn hf hM
  let V : DefectBordism M N :=
    { complex := W.complex
      inMap := fun v => W.inMap (f v)
      outMap := W.outMap
      injOn_in := h.injOn_in
      injOn_out := h.injOn_out
      label_in := h.label_in
      label_out := h.label_out
      disjoint_ends := h.disjoint_ends
      isModelled := h.isModelled
      cone_in := h.cone_in
      cone_out := h.cone_out }
  exact ⟨V, rfl, (Quotient.sound (renumber_comp_collarEquiv W.hasEnds hf hM)).symm⟩

variable {X : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label} {δ : ℝ}
  {ψ : N.complex.Space → Fin 3 → ℝ}

/-- A renaming before a normal form renames the places of the incoming end. -/
theorem IsNormal.rename {g : M' ⟶ N} {ρ : M'.complex.Space → Fin 3 → ℝ}
    (h : IsNormal g δ ψ X μ ρ) {f : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hM : M'.complex = M.complex.map f) {ρ' : M.complex.Space → Fin 3 → ℝ}
    (hρ : ∀ (x : M.complex.Space) (z : M'.complex.Space),
      z.1 = markPoint f M.complex.vertexFinset x.1 → ρ z = ρ' x) :
    IsNormal (DefectObj.renameHom f hf hM ≫ g) δ ψ X μ ρ' := by
  obtain ⟨W, rfl, hW⟩ := h.pictured
  obtain ⟨V, hV, e⟩ := W.exists_twistIn hf hM
  refine { h with depth_le := fun x => ?_, pictured := ⟨V, e, hV ▸ hW.twistIn hf hM hρ⟩ }
  obtain ⟨z, hz⟩ : ∃ z : M'.complex.Space, z.1 = markPoint f M.complex.vertexFinset x.1 :=
    ⟨⟨_, hM ▸ (pushPoint hf x).2⟩, rfl⟩
  exact hρ x z hz ▸ h.depth_le z

/-- Marking by the identity changes nothing. -/
theorem markPoint_id_self (r : S.complex.Space) :
    markPoint id S.complex.vertexFinset r.1 = r.1 := by
  funext v
  by_cases hv : v ∈ S.complex.vertexFinset
  · exact markPoint_apply (f := id) (Set.injOn_id _) hv r.1
  · rw [markPoint_eq_zero (by simpa using hv), r.2.2.1 v hv]

/-- The marks of the vertices of a first summand. -/
theorem exists_left_point (x : M.complex.Space) :
    ∃ z : (M.tensor P).complex.Space, z.1 = markPoint (2 * ·) M.complex.vertexFinset x.1 :=
  ⟨(Sub.union_left _ _).point (pushPoint (injOn_two_mul _) x), rfl⟩

/-- The marks of the vertices of a second summand. -/
theorem exists_right_point (x : P.complex.Space) :
    ∃ z : (M.tensor P).complex.Space, z.1 = markPoint (2 * · + 1) P.complex.vertexFinset x.1 :=
  ⟨(Sub.union_right (meetAlong_two M.complex P.complex).label_eq
    (meetAlong_two M.complex P.complex).orient_eq).point (pushPoint (injOn_two_mul_add_one _) x),
    rfl⟩

/-- The vertices of the first summand become vertices of the union. -/
theorem mem_tensor_left {v : ℕ} (hv : v ∈ M.complex.vertexFinset) :
    2 * v ∈ (M.tensor P).complex.vertexFinset :=
  mem_vertexFinset.2 (vertices_union.ge (.inl ((vertices_map (injOn_two_mul _)).ge
    ⟨v, mem_vertexFinset.1 hv, rfl⟩)))

/-- The vertices of the second summand become vertices of the union. -/
theorem mem_tensor_right {v : ℕ} (hv : v ∈ P.complex.vertexFinset) :
    2 * v + 1 ∈ (M.tensor P).complex.vertexFinset :=
  mem_vertexFinset.2 (vertices_union.ge (.inr ((vertices_map (injOn_two_mul_add_one _)).ge
    ⟨v, mem_vertexFinset.1 hv, rfl⟩)))

variable {a : M.complex.Space → Fin 3 → ℝ} {b : P.complex.Space → Fin 3 → ℝ}
  {c : Q.complex.Space → Fin 3 → ℝ}

/-- The associator before a normal form rebrackets the places. -/
theorem IsNormal.associator {g : M ⊗ (P ⊗ Q) ⟶ N}
    (h : IsNormal g δ ψ X μ (tensorPlace a (tensorPlace b c))) :
    IsNormal ((α_ M P Q).hom ≫ g) δ ψ X μ (tensorPlace (tensorPlace a b) c) := by
  refine h.rename (ρ' := tensorPlace (tensorPlace a b) c) injective_assocRename.injOn
    (DefectObj.complex_assoc M P Q) fun x z hz => ?_
  rcases exists_tensor_point (M.tensor P) Q x with ⟨y, hy⟩ | ⟨r, hr⟩
  · rw [tensorPlace_left y x hy]
    rcases exists_tensor_point M P y with ⟨p, hp⟩ | ⟨r, hr⟩
    · rw [tensorPlace_left p y hp, tensorPlace_left p z]
      have hx : x.1 = markPoint (fun v => 2 * (2 * v)) M.complex.vertexFinset p.1 := by
        rw [hy, hp, markPoint_markPoint fun v hv _ => mem_tensor_left hv]
        rfl
      rw [hz, hx, markPoint_markPoint fun v hv _ => mem_tensor_left (mem_tensor_left hv)]
      exact markPoint_congr (fun v _ => by simp) _
    · obtain ⟨z', hz'⟩ := exists_left_point (P := Q) r
      rw [tensorPlace_right r y hr, tensorPlace_right z' z, tensorPlace_left r z' hz']
      have hx : x.1 = markPoint (fun v => 2 * (2 * v + 1)) P.complex.vertexFinset r.1 := by
        rw [hy, hr, markPoint_markPoint fun v hv _ => mem_tensor_right hv]
        rfl
      rw [hz, hx, hz', markPoint_markPoint fun v hv _ => mem_tensor_left (mem_tensor_right hv),
        markPoint_markPoint fun v hv _ => mem_tensor_left hv]
      exact markPoint_congr (fun v _ => by simp) _
  · obtain ⟨z', hz'⟩ := exists_right_point (M := P) r
    rw [tensorPlace_right r x hr, tensorPlace_right z' z, tensorPlace_right r z' hz']
    rw [hz, hr, hz', markPoint_markPoint fun v hv _ => mem_tensor_right hv,
      markPoint_markPoint fun v hv _ => mem_tensor_right hv]
    exact markPoint_congr (fun v _ => by simp) _

/-- The left unitor before a normal form forgets the empty summand. -/
theorem IsNormal.leftUnitor {g : S ⟶ N} {ρ : S.complex.Space → Fin 3 → ℝ}
    (h : IsNormal g δ ψ X μ ρ) (e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsNormal ((λ_ S).hom ≫ g) δ ψ X μ (tensorPlace e ρ) := by
  refine h.rename (DefectObj.injOn_half_emptyTensor S) (DefectObj.complex_half_emptyTensor S)
    fun x z hz => ?_
  rcases exists_tensor_point (DefectObj.empty D) S x with ⟨y, hy⟩ | ⟨r, hr⟩
  · exact absurd (StratifiedComplex.nonempty_of_mem_faces y.2.2.2.1) (by
      have := y.2.2.2.1
      simp [DefectObj.empty, StratifiedComplex.faces, StratifiedComplex.empty] at this)
  · rw [tensorPlace_right r x hr]
    refine congrArg ρ (Subtype.ext ?_)
    rw [hz, hr, markPoint_markPoint fun v hv _ => mem_tensor_right hv]
    refine (markPoint_congr (g := id) (fun v _ => ?_) _).trans (markPoint_id_self r)
    simp
    omega

/-- The right unitor before a normal form forgets the empty summand. -/
theorem IsNormal.rightUnitor {g : S ⟶ N} {ρ : S.complex.Space → Fin 3 → ℝ}
    (h : IsNormal g δ ψ X μ ρ) (e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsNormal ((ρ_ S).hom ≫ g) δ ψ X μ (tensorPlace ρ e) := by
  refine h.rename (DefectObj.injOn_half_tensorEmpty S) (DefectObj.complex_half_tensorEmpty S)
    fun x z hz => ?_
  rcases exists_tensor_point S (DefectObj.empty D) x with ⟨r, hr⟩ | ⟨y, hy⟩
  · rw [tensorPlace_left r x hr]
    refine congrArg ρ (Subtype.ext ?_)
    rw [hz, hr, markPoint_markPoint fun v hv _ => mem_tensor_left hv]
    refine (markPoint_congr (g := id) (fun v _ => ?_) _).trans (markPoint_id_self r)
    simp
  · exact absurd (StratifiedComplex.nonempty_of_mem_faces y.2.2.2.1) (by
      have := y.2.2.2.1
      simp [DefectObj.empty, StratifiedComplex.faces, StratifiedComplex.empty] at this)

/-- The inverse left unitor before a normal form drops the places of the empty summand. -/
theorem IsNormal.leftUnitor_inv {g : 𝟙_ (DefectObj D) ⊗ S ⟶ N}
    {e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ} {ρ : S.complex.Space → Fin 3 → ℝ}
    (h : IsNormal g δ ψ X μ (tensorPlace e ρ)) :
    IsNormal ((λ_ S).inv ≫ g) δ ψ X μ ρ :=
  h.rename (injOn_two_mul_add_one _) (DefectObj.complex_empty_tensor S) fun x z hz =>
    tensorPlace_right x z hz

/-- The inverse right unitor before a normal form drops the places of the empty summand. -/
theorem IsNormal.rightUnitor_inv {g : S ⊗ 𝟙_ (DefectObj D) ⟶ N}
    {e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ} {ρ : S.complex.Space → Fin 3 → ℝ}
    (h : IsNormal g δ ψ X μ (tensorPlace ρ e)) :
    IsNormal ((ρ_ S).inv ≫ g) δ ψ X μ ρ :=
  h.rename (injOn_two_mul _) (DefectObj.complex_tensor_empty S) fun x z hz =>
    tensorPlace_left x z hz

/-- The braiding before a normal form exchanges the places. -/
theorem IsNormal.braiding {g : P ⊗ M ⟶ N} (h : IsNormal g δ ψ X μ (tensorPlace b a)) :
    IsNormal ((β_ M P).hom ≫ g) δ ψ X μ (tensorPlace a b) := by
  refine h.rename injective_swapRename.injOn (DefectObj.complex_swap M P) fun x z hz => ?_
  rcases exists_tensor_point M P x with ⟨p, hp⟩ | ⟨r, hr⟩
  · rw [tensorPlace_left p x hp, tensorPlace_right p z]
    rw [hz, hp, markPoint_markPoint fun v hv _ => mem_tensor_left hv]
    exact markPoint_congr (fun v _ => by simp [swapRename]) _
  · rw [tensorPlace_right r x hr, tensorPlace_left r z]
    rw [hz, hr, markPoint_markPoint fun v hv _ => mem_tensor_right hv]
    exact markPoint_congr (fun v _ => by simp [swapRename]) _

/-- The exchange of the middle two of four summands, on vertices. -/
def middleSwap (v : ℕ) : ℕ := if v % 4 = 2 then v - 1 else if v % 4 = 1 then v + 1 else v

variable {T : DefectObj D} {d : T.complex.Space → Fin 3 → ℝ}

/-- The exchange of the middle two of four summands is a renaming. -/
theorem exists_tensorμ_eq_renameHom :
    ∃ hf hN, tensorμ M P Q T = DefectObj.renameHom (M := (M.tensor P).tensor (Q.tensor T))
      (N := (M.tensor Q).tensor (P.tensor T)) middleSwap hf hN := by
  have key : ∀ {A B : DefectObj D} {f : ℕ → ℕ} {hf : Set.InjOn f A.complex.vertices}
      {hN : B.complex = A.complex.map f}, (∀ v, f v = middleSwap v) →
      ∃ hf' hN', DefectObj.renameHom f hf hN = DefectObj.renameHom middleSwap hf' hN' :=
    fun {A B f hf hN} h => by
      obtain rfl : f = middleSwap := funext h
      exact ⟨hf, hN, rfl⟩
  change ∃ hf hN,
    (DefectObj.assocIso M P (Q.tensor T)).hom ≫
      DefectObj.tensorMor (𝟙 M) (DefectObj.assocIso P Q T).inv ≫
      DefectObj.tensorMor (𝟙 M) (DefectObj.tensorMor (DefectObj.swapIso P Q).hom (𝟙 T)) ≫
      DefectObj.tensorMor (𝟙 M) (DefectObj.assocIso Q P T).hom ≫
      (DefectObj.assocIso M Q (P.tensor T)).inv = DefectObj.renameHom middleSwap hf hN
  simp only [DefectObj.assocIso, DefectObj.swapIso, DefectObj.renameIso,
    DefectObj.id_eq_renameHom, DefectObj.tensorMor_renameHom, DefectObj.renameHom_comp]
  refine key fun v => ?_
  clear key
  rcases exists_eq_four_mul_or v with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp [middleSwap]
    split_ifs <;> omega
  · simp [middleSwap]
    split_ifs <;> omega
  · rcases (⟨a / 2, by omega⟩ : ∃ c, a = 2 * c ∨ a = 2 * c + 1) with ⟨c, rfl | rfl⟩ <;>
      simp [middleSwap] <;> split_ifs <;> omega

/-- The exchange of the middle two of four summands before a normal form exchanges their
places. -/
theorem IsNormal.tensorμ {g : (M ⊗ Q) ⊗ (P ⊗ T) ⟶ N}
    (h : IsNormal g δ ψ X μ (tensorPlace (tensorPlace a c) (tensorPlace b d))) :
    IsNormal (MonoidalCategory.tensorμ M P Q T ≫ g) δ ψ X μ
      (tensorPlace (tensorPlace a b) (tensorPlace c d)) := by
  obtain ⟨hf, hN, e⟩ := exists_tensorμ_eq_renameHom (M := M) (P := P) (Q := Q) (T := T)
  rw [e]
  refine h.rename hf hN fun x z hz => ?_
  rcases exists_tensor_point (M.tensor P) (Q.tensor T) x with ⟨y, hy⟩ | ⟨y, hy⟩
  · rw [tensorPlace_left y x hy]
    rcases exists_tensor_point M P y with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨z', hz'⟩ := exists_left_point (P := Q) r
      rw [tensorPlace_left r y hr, tensorPlace_left z' z, tensorPlace_left r z' hz']
      have hx : x.1 = markPoint (fun v => 2 * (2 * v)) M.complex.vertexFinset r.1 := by
        rw [hy, hr, markPoint_markPoint fun v hv _ => mem_tensor_left hv]
        rfl
      rw [hz, hx, hz', markPoint_markPoint fun v hv _ => mem_tensor_left (mem_tensor_left hv),
        markPoint_markPoint fun v hv _ => mem_tensor_left hv]
      exact markPoint_congr (fun v _ => by simp [middleSwap]; split_ifs <;> omega) _
    · obtain ⟨z', hz'⟩ := exists_left_point (P := T) r
      rw [tensorPlace_right r y hr, tensorPlace_right z' z, tensorPlace_left r z' hz']
      have hx : x.1 = markPoint (fun v => 2 * (2 * v + 1)) P.complex.vertexFinset r.1 := by
        rw [hy, hr, markPoint_markPoint fun v hv _ => mem_tensor_right hv]
        rfl
      rw [hz, hx, hz', markPoint_markPoint fun v hv _ => mem_tensor_left (mem_tensor_right hv),
        markPoint_markPoint fun v hv _ => mem_tensor_left hv]
      exact markPoint_congr (fun v _ => by simp [middleSwap]; split_ifs <;> omega) _
  · rw [tensorPlace_right y x hy]
    rcases exists_tensor_point Q T y with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨z', hz'⟩ := exists_right_point (M := M) r
      rw [tensorPlace_left r y hr, tensorPlace_left z' z, tensorPlace_right r z' hz']
      have hx : x.1 = markPoint (fun v => 2 * (2 * v) + 1) Q.complex.vertexFinset r.1 := by
        rw [hy, hr, markPoint_markPoint fun v hv _ => mem_tensor_left hv]
        rfl
      rw [hz, hx, hz', markPoint_markPoint fun v hv _ => mem_tensor_right (mem_tensor_left hv),
        markPoint_markPoint fun v hv _ => mem_tensor_right hv]
      exact markPoint_congr (fun v _ => by simp [middleSwap]; split_ifs <;> omega) _
    · obtain ⟨z', hz'⟩ := exists_right_point (M := P) r
      rw [tensorPlace_right r y hr, tensorPlace_right z' z, tensorPlace_right r z' hz']
      have hx : x.1 = markPoint (fun v => 2 * (2 * v + 1) + 1) T.complex.vertexFinset r.1 := by
        rw [hy, hr, markPoint_markPoint fun v hv _ => mem_tensor_right hv]
        rfl
      rw [hz, hx, hz', markPoint_markPoint fun v hv _ => mem_tensor_right (mem_tensor_right hv),
        markPoint_markPoint fun v hv _ => mem_tensor_right hv]
      exact markPoint_congr (fun v _ => by simp [middleSwap]; split_ifs <;> omega) _

end DefectTQFT

end
