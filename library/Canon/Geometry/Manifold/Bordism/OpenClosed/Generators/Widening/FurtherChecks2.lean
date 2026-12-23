import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators


open Set Topology

universe u v

namespace OpenClosedCobordism

theorem windowNumber_eq_of_equivalent {S : Type v} {C D : OpenClosedCobordism.{u} S}
    {B : Set (EuclideanSpace ℝ (Fin 2))} {Φ : B → C.carrier} {Ψ : B → D.carrier}
    (hCD : C.Equivalent D B Φ Ψ) (s : S) : C.windowNumber s = D.windowNumber s := by
  obtain ⟨h, -, -, hcol⟩ := hCD
  let e : C.carrier ≃ₜ D.carrier := h.toDiffeomorph.toHomeomorph
  let f : C.faces.face 1 ≃ₜ D.faces.face 1 :=
    (e.image (C.faces.face 1)).trans (Homeomorph.setCongr (h.image_face 1))
  have hcol' : ∀ p, D.colouring (.mk (f p)) = C.colouring (.mk p) := fun p => hcol p (f p) rfl
  have hcirc : ∀ p, Nonempty (connectedComponent p ≃ₜ Circle) ↔
      Nonempty (connectedComponent (f p) ≃ₜ Circle) := fun p => by
    have hcc : f '' connectedComponent p = connectedComponent (f p) := by
      rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
        f.image_connectedComponentIn (mem_univ p), Set.image_univ_of_surjective f.surjective]
    let k : connectedComponent p ≃ₜ connectedComponent (f p) :=
      (f.image _).trans (Homeomorph.setCongr hcc)
    exact ⟨fun ⟨a⟩ => ⟨k.symm.trans a⟩, fun ⟨a⟩ => ⟨k.trans a⟩⟩
  let E : ConnectedComponents (C.faces.face 1) ≃ ConnectedComponents (D.faces.face 1) :=
    { toFun := f.continuous.connectedComponentsMap
      invFun := f.symm.continuous.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
        simp only [Continuous.connectedComponentsMap_mk, Homeomorph.symm_apply_apply]
      right_inv := fun d => by
        obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
        simp only [Continuous.connectedComponentsMap_mk, Homeomorph.apply_symm_apply] }
  have hE : ∀ p, E (.mk p) = .mk (f p) := fun p =>
    Continuous.connectedComponentsMap_mk f.continuous p
  have hE' : ∀ q, E.symm (.mk q) = .mk (f.symm q) := fun q =>
    Continuous.connectedComponentsMap_mk f.symm.continuous q
  have hmem : ∀ p, (C.colouring (.mk p) = s ∧ ∃ x, ConnectedComponents.mk x = .mk p ∧
      Nonempty (connectedComponent x ≃ₜ Circle)) ↔ (D.colouring (.mk (f p)) = s ∧
      ∃ x, ConnectedComponents.mk x = .mk (f p) ∧ Nonempty (connectedComponent x ≃ₜ Circle)) := by
    intro p
    rw [hcol']
    refine and_congr Iff.rfl ⟨fun ⟨x, hx, hc⟩ => ⟨f x, ?_, (hcirc x).1 hc⟩,
      fun ⟨x, hx, hc⟩ => ⟨f.symm x, ?_, (hcirc (f.symm x)).2 (by rwa [f.apply_symm_apply])⟩⟩
    · rw [← hE, ← hE, hx]
    · rw [← hE', hx, ← hE, E.symm_apply_apply]
  unfold windowNumber
  refine Set.ncard_congr (fun c _ => E c) ?_ (fun a b _ _ hab => E.injective hab) ?_
  · intro c hc
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hE]
    exact (hmem p).1 hc
  · intro d hd
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
    refine ⟨.mk (f.symm q), (hmem (f.symm q)).2 (by rwa [f.apply_symm_apply]), ?_⟩
    rw [hE, f.apply_symm_apply]

end OpenClosedCobordism

namespace OpenClosedObject.Hom

theorem windowNumber_mk {S : Type v} {x y : OpenClosedObject S}
    (P : OpenClosedObject.HomRep.{u} x y) (s : S) :
    OpenClosedObject.Hom.windowNumber (Quot.mk _ P : OpenClosedObject.Hom.{u} x y) s =
      P.cob.windowNumber s := by
  have key : ∀ Q : OpenClosedObject.HomRep.{u} x y,
      (Quot.mk _ Q : OpenClosedObject.Hom.{u} x y) = Quot.mk _ P →
        Q.cob.windowNumber s = P.cob.windowNumber s := by
    intro Q hQ
    have hg := Quot.eqvGen_exact hQ
    clear hQ
    induction hg with
    | rel a b hab => exact OpenClosedCobordism.windowNumber_eq_of_equivalent hab s
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hset : {k | ∃ Q : OpenClosedObject.HomRep.{u} x y,
      Quot.mk _ Q = (Quot.mk _ P : OpenClosedObject.Hom.{u} x y) ∧ Q.cob.windowNumber s = k} =
        {P.cob.windowNumber s} := by
    ext k
    exact ⟨fun ⟨Q, hQ, hk⟩ => hk ▸ key Q hQ, fun hk => ⟨P, rfl, hk.symm⟩⟩
  unfold OpenClosedObject.Hom.windowNumber
  rw [hset, csSup_singleton]

end OpenClosedObject.Hom
